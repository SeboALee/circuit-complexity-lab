/*
 * drup_check.c — independent DRUP proof checker (forward checking), written from scratch for this
 * project. Same job as proof_check.py, about 100x faster; used for the large proofs behind the
 * size-7 classes of 4-input functions, whose proofs were too slow for the Python checker.
 *
 * Usage:  drup_check FORMULA.cnf PROOF.drup
 * Prints  "VERIFIED - ..." and exits 0, or "NOT VERIFIED - ..." and exits 1.
 *
 * Method (plain words):
 *  - Keep a clause database with two watched literals per clause and a persistent "base"
 *    assignment: every literal forced by unit propagation from the database alone.
 *  - For each added clause C in the proof: temporarily assign the negation of every literal of C,
 *    unit-propagate, and require a conflict (C is RUP). Then undo and add C.
 *  - The proof is accepted when the empty clause passes this test, or when the database becomes
 *    contradictory by unit propagation.
 *  - Deletions: a clause is removed unless it is the reason for a base literal (then the deletion
 *    is ignored, as drat-trim does for unit deletions). Ignoring a deletion is always sound:
 *    every clause in the database is implied by the original formula, so keeping one can never
 *    make a false lemma pass.
 *
 * Long, plain code on purpose (owner preference: readable over short).
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ------------------------------------------------------------------ growable int arrays */

typedef struct {
    int *data;
    int size;
    int capacity;
} IntVec;

static void vec_push(IntVec *v, int x) {
    if (v->size == v->capacity) {
        v->capacity = v->capacity ? 2 * v->capacity : 4;
        v->data = (int *)realloc(v->data, sizeof(int) * (size_t)v->capacity);
        if (!v->data) { fprintf(stderr, "out of memory\n"); exit(2); }
    }
    v->data[v->size++] = x;
}

/* ------------------------------------------------------------------ global state */

typedef struct {
    int *lits;        /* literals; positions 0 and 1 are watched (for length >= 2) */
    int length;
    int deleted;
    unsigned long long key_hash;
    int *sorted;      /* sorted copy, for matching deletions */
} Clause;

static Clause *clauses = NULL;
static int num_clauses = 0, cap_clauses = 0;

static int max_var = 0;
static signed char *value = NULL;  /* per variable: 0 unassigned, 1 true, -1 false */
static int *reason = NULL;         /* per variable: clause id forcing it at base level, -1 none */
static int *is_base = NULL;        /* per variable: 1 if assigned at base level */
static IntVec *watches = NULL;     /* indexed by literal code */
static IntVec trail = {0, 0, 0};
static int base_trail_size = 0;    /* trail[0 .. base_trail_size) are base literals */
static int inconsistent = 0;       /* database refuted by unit propagation */

/* hash table for deletion lookup: bucket -> list of clause ids */
#define NUM_BUCKETS (1 << 22)
static IntVec *buckets = NULL;

static long long lemmas_checked = 0, deletions_done = 0, deletions_ignored = 0;

static int lit_code(int lit) { return lit > 0 ? 2 * lit : 2 * (-lit) + 1; }

static int lit_value(int lit) {
    int v = value[abs(lit)];
    return lit > 0 ? v : -v;
}

static void ensure_var(int var) {
    if (var <= max_var) return;
    int new_max = var > 2 * max_var ? var : 2 * max_var;
    value = (signed char *)realloc(value, (size_t)(new_max + 1));
    reason = (int *)realloc(reason, sizeof(int) * (size_t)(new_max + 1));
    is_base = (int *)realloc(is_base, sizeof(int) * (size_t)(new_max + 1));
    watches = (IntVec *)realloc(watches, sizeof(IntVec) * (size_t)(2 * new_max + 2));
    if (!value || !reason || !is_base || !watches) { fprintf(stderr, "out of memory\n"); exit(2); }
    for (int v = max_var + 1; v <= new_max; v++) { value[v] = 0; reason[v] = -1; is_base[v] = 0; }
    for (int c = 2 * max_var + 2; c < 2 * new_max + 2; c++) { watches[c].data = NULL; watches[c].size = 0; watches[c].capacity = 0; }
    max_var = new_max;
}

static int compare_ints(const void *a, const void *b) {
    int x = *(const int *)a, y = *(const int *)b;
    return (x > y) - (x < y);
}

static unsigned long long hash_sorted(const int *sorted, int length) {
    unsigned long long h = 1469598103934665603ULL;
    for (int i = 0; i < length; i++) { h ^= (unsigned long long)(unsigned int)sorted[i]; h *= 1099511628211ULL; }
    h ^= (unsigned long long)length;
    return h;
}

/* ------------------------------------------------------------------ assignment and propagation */

static void assign(int lit, int why, int at_base) {
    int var = abs(lit);
    value[var] = lit > 0 ? 1 : -1;
    reason[var] = at_base ? why : -1;
    is_base[var] = at_base;
    vec_push(&trail, lit);
}

/* Propagate from trail position `head`. Returns 1 on conflict. */
static int propagate(int head, int at_base) {
    while (head < trail.size) {
        int lit = trail.data[head++];
        int false_lit = -lit;
        IntVec *list = &watches[lit_code(false_lit)];
        int read = 0, write = 0;
        int conflict = 0;
        while (read < list->size) {
            int cid = list->data[read++];
            Clause *c = &clauses[cid];
            if (c->deleted) continue;              /* drop lazily */
            if (c->lits[0] == false_lit) { c->lits[0] = c->lits[1]; c->lits[1] = false_lit; }
            if (lit_value(c->lits[0]) == 1) { list->data[write++] = cid; continue; }
            int moved = 0;
            for (int k = 2; k < c->length; k++) {
                if (lit_value(c->lits[k]) != -1) {
                    int tmp = c->lits[1]; c->lits[1] = c->lits[k]; c->lits[k] = tmp;
                    vec_push(&watches[lit_code(c->lits[1])], cid);
                    moved = 1;
                    break;
                }
            }
            if (moved) continue;
            list->data[write++] = cid;
            if (lit_value(c->lits[0]) == -1) {
                conflict = 1;
                while (read < list->size) list->data[write++] = list->data[read++];
                break;
            }
            assign(c->lits[0], cid, at_base);
        }
        list->size = write;
        if (conflict) return 1;
    }
    return 0;
}

static void undo_to(int size) {
    for (int i = size; i < trail.size; i++) {
        int var = abs(trail.data[i]);
        value[var] = 0; reason[var] = -1; is_base[var] = 0;
    }
    trail.size = size;
}

/* ------------------------------------------------------------------ database operations */

static void add_clause(const int *lits_in, int length) {
    if (inconsistent) return;
    /* copy, drop duplicate literals, detect tautology */
    int *lits = (int *)malloc(sizeof(int) * (size_t)(length > 0 ? length : 1));
    int n = 0;
    for (int i = 0; i < length; i++) {
        int dup = 0, taut = 0;
        for (int j = 0; j < n; j++) { if (lits[j] == lits_in[i]) dup = 1; if (lits[j] == -lits_in[i]) taut = 1; }
        if (taut) { free(lits); return; }
        if (!dup) lits[n++] = lits_in[i];
    }
    for (int i = 0; i < n; i++) ensure_var(abs(lits[i]));
    if (n == 0) { inconsistent = 1; free(lits); return; }

    if (num_clauses == cap_clauses) {
        cap_clauses = cap_clauses ? 2 * cap_clauses : 1024;
        clauses = (Clause *)realloc(clauses, sizeof(Clause) * (size_t)cap_clauses);
        if (!clauses) { fprintf(stderr, "out of memory\n"); exit(2); }
    }
    int cid = num_clauses++;
    Clause *c = &clauses[cid];
    c->lits = lits; c->length = n; c->deleted = 0;
    c->sorted = (int *)malloc(sizeof(int) * (size_t)n);
    memcpy(c->sorted, lits, sizeof(int) * (size_t)n);
    qsort(c->sorted, (size_t)n, sizeof(int), compare_ints);
    c->key_hash = hash_sorted(c->sorted, n);
    vec_push(&buckets[c->key_hash & (NUM_BUCKETS - 1)], cid);

    /* order literals: non-false (under base) first */
    int front = 0;
    for (int i = 0; i < n; i++) {
        if (lit_value(lits[i]) != -1) { int tmp = lits[front]; lits[front] = lits[i]; lits[i] = tmp; front++; }
    }
    if (n == 1) {
        /* unit clause: no watches; assign at base */
        if (lit_value(lits[0]) == -1) { inconsistent = 1; return; }
        if (lit_value(lits[0]) == 0) {
            int start = trail.size;
            assign(lits[0], cid, 1);
            if (propagate(start, 1)) inconsistent = 1;
            base_trail_size = trail.size;
        }
        return;
    }
    vec_push(&watches[lit_code(lits[0])], cid);
    vec_push(&watches[lit_code(lits[1])], cid);
    if (front == 0) { inconsistent = 1; return; }               /* all literals false at base */
    if (front == 1 && lit_value(lits[0]) == 0) {                /* unit at base */
        int start = trail.size;
        assign(lits[0], cid, 1);
        if (propagate(start, 1)) inconsistent = 1;
        base_trail_size = trail.size;
    }
}

static void delete_clause(const int *lits_in, int length) {
    int *sorted = (int *)malloc(sizeof(int) * (size_t)(length > 0 ? length : 1));
    int n = 0;
    for (int i = 0; i < length; i++) {
        int dup = 0;
        for (int j = 0; j < n; j++) if (sorted[j] == lits_in[i]) dup = 1;
        if (!dup) sorted[n++] = lits_in[i];
    }
    qsort(sorted, (size_t)n, sizeof(int), compare_ints);
    unsigned long long h = hash_sorted(sorted, n);
    IntVec *bucket = &buckets[h & (NUM_BUCKETS - 1)];
    for (int i = bucket->size - 1; i >= 0; i--) {
        Clause *c = &clauses[bucket->data[i]];
        if (c->deleted || c->key_hash != h || c->length != n) continue;
        if (memcmp(c->sorted, sorted, sizeof(int) * (size_t)n) != 0) continue;
        int cid = bucket->data[i];
        /* keep clauses that are reasons for base literals (sound: keeping is always allowed) */
        int is_reason = 0;
        for (int k = 0; k < c->length; k++) {
            int var = abs(c->lits[k]);
            if (is_base[var] && reason[var] == cid) { is_reason = 1; break; }
        }
        if (is_reason) { deletions_ignored++; free(sorted); return; }
        c->deleted = 1;
        bucket->data[i] = bucket->data[bucket->size - 1];
        bucket->size--;
        deletions_done++;
        free(sorted);
        return;
    }
    deletions_ignored++;   /* not found: nothing to delete */
    free(sorted);
}

/* RUP check of a lemma. Returns 1 if negating it propagates to a conflict. */
static int check_lemma(const int *lits, int length) {
    lemmas_checked++;
    if (inconsistent) return 1;
    int saved = trail.size;
    int result = 0;
    for (int i = 0; i < length; i++) ensure_var(abs(lits[i]));
    for (int i = 0; i < length; i++) {
        int v = lit_value(lits[i]);
        if (v == 1) { result = 1; break; }                 /* lemma already true: negation conflicts */
        if (v == 0) assign(-lits[i], -1, 0);
    }
    if (!result) result = propagate(saved, 0);
    undo_to(saved);
    return result;
}

/* ------------------------------------------------------------------ parsing */

static int read_clause_line(FILE *f, IntVec *out, int *is_delete, int allow_d) {
    /* read literals until 0; skip comments; return 0 at EOF */
    out->size = 0;
    *is_delete = 0;
    int ch;
    for (;;) {
        ch = fgetc(f);
        while (ch == ' ' || ch == '\t' || ch == '\n' || ch == '\r') ch = fgetc(f);
        if (ch == EOF) return 0;
        if (ch == 'c' || ch == 'p') { while (ch != '\n' && ch != EOF) ch = fgetc(f); continue; }
        if (allow_d && ch == 'd') { *is_delete = 1; continue; }
        ungetc(ch, f);
        int lit;
        if (fscanf(f, "%d", &lit) != 1) { fprintf(stderr, "parse error\n"); exit(2); }
        if (lit == 0) return 1;
        vec_push(out, lit);
    }
}

int main(int argc, char **argv) {
    if (argc != 3) { fprintf(stderr, "usage: drup_check FORMULA.cnf PROOF.drup\n"); return 2; }
    buckets = (IntVec *)calloc(NUM_BUCKETS, sizeof(IntVec));
    ensure_var(1);
    FILE *formula = fopen(argv[1], "r");
    FILE *proof = fopen(argv[2], "r");
    if (!formula || !proof) { fprintf(stderr, "cannot open input\n"); return 2; }

    IntVec line = {0, 0, 0};
    int is_delete;
    long long formula_clauses = 0;
    while (read_clause_line(formula, &line, &is_delete, 0)) { add_clause(line.data, line.size); formula_clauses++; }
    fclose(formula);

    long long proof_line = 0;
    while (read_clause_line(proof, &line, &is_delete, 1)) {
        proof_line++;
        if (is_delete) { delete_clause(line.data, line.size); continue; }
        if (!check_lemma(line.data, line.size)) {
            printf("NOT VERIFIED - lemma at proof line %lld is not RUP (%lld lemmas checked)\n", proof_line, lemmas_checked);
            return 1;
        }
        if (line.size == 0) {
            printf("VERIFIED - empty clause at proof line %lld (%lld formula clauses, %lld lemmas, %lld deletions, %lld ignored)\n",
                   proof_line, formula_clauses, lemmas_checked, deletions_done, deletions_ignored);
            return 0;
        }
        add_clause(line.data, line.size);
    }
    fclose(proof);
    if (inconsistent) {
        printf("VERIFIED - database refuted by unit propagation (%lld lemmas checked)\n", lemmas_checked);
        return 0;
    }
    printf("NOT VERIFIED - proof ended without a contradiction (%lld lemmas checked)\n", lemmas_checked);
    return 1;
}
