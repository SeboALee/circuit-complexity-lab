/* Independent count of the classes of Wang's table (Wang arXiv:2603.07280, used by
 * Rudich–Rousseau arXiv:2610.01639 and Tomar arXiv:2610.11823).
 *
 * Claim checked (RR paper §5.2, fact (1)): subspaces of F2^9 = M_3(F2), up to the symmetries
 * X -> P X Q (P, Q in GL_3(F2)) and X -> X^T, fall into 496 classes, with
 * 1, 3, 14, 68, 162, 162, 68, 14, 3, 1 classes in dimensions 9, 8, ..., 0.
 * (Conditions live in the dual of the space of A; the contragredient action is again
 * X -> P' X Q' plus transpose for the full group, so the orbit counts are the same.)
 *
 * Method: enumerate every subspace once by its reduced row echelon basis, then union-find
 * over the images under a generating set of the group: the 6 elementary transvections
 * acting on the left, the 6 acting on the right (they generate SL_3(F2) = GL_3(F2)), and
 * transposition. Written from the definition only; shares no code with RR or Tomar.
 * Build: cc -O2 -o wang_orbits wang_orbits.c ; run: ./wang_orbits
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/* matrix X in M_3(F2) as 9 bits, bit (3*r + c) = X[r][c] */
static int getb(int x, int r, int c) { return (x >> (3 * r + c)) & 1; }

static int mat_apply_left(int E, int x) { /* E*x, E as 9-bit matrix */
    int y = 0;
    for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) {
        int s = 0;
        for (int k = 0; k < 3; k++) s ^= getb(E, r, k) & getb(x, k, c);
        y |= s << (3 * r + c);
    }
    return y;
}
static int mat_apply_right(int E, int x) { /* x*E */
    int y = 0;
    for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) {
        int s = 0;
        for (int k = 0; k < 3; k++) s ^= getb(x, r, k) & getb(E, k, c);
        y |= s << (3 * r + c);
    }
    return y;
}
static int transpose(int x) {
    int y = 0;
    for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) y |= getb(x, r, c) << (3 * c + r);
    return y;
}

/* canonical form: reduced echelon basis, pivot = highest set bit, sorted by pivot descending;
 * packed into a uint64 (at most 9 vectors x 9 bits = 81 bits -> use two words) */
typedef struct { uint64_t lo, hi; } key_t2;

static int canon(int *v, int n, int *out) { /* returns dimension, out sorted desc */
    int basis[9] = {0}; /* basis[p] has pivot p */
    for (int i = 0; i < n; i++) {
        int x = v[i];
        for (int p = 8; p >= 0; p--) if ((x >> p) & 1) { if (basis[p]) x ^= basis[p]; else { basis[p] = x; break; } }
    }
    /* full reduction */
    for (int p = 0; p < 9; p++) if (basis[p])
        for (int q = p + 1; q < 9; q++) if (basis[q] && ((basis[q] >> p) & 1)) basis[q] ^= basis[p];
    int d = 0;
    for (int p = 8; p >= 0; p--) if (basis[p]) out[d++] = basis[p];
    return d;
}
static key_t2 pack(int *b, int d) {
    key_t2 k = {0, 0};
    for (int i = 0; i < d; i++) {
        int bit = 9 * i;
        if (bit < 54) k.lo |= (uint64_t)b[i] << bit; else k.hi |= (uint64_t)b[i] << (bit - 54);
    }
    k.hi |= (uint64_t)d << 40; /* include dimension */
    return k;
}

/* hash table: key -> index */
static key_t2 *keys; static int32_t *slot; static uint64_t cap;
static uint64_t hsh(key_t2 k) { uint64_t h = k.lo * 0x9E3779B97F4A7C15ULL ^ (k.hi + 0x632BE59BD9B4E019ULL) * 0xC2B2AE3D27D4EB4FULL; return h ^ (h >> 29); }
static int nsub = 0;
static int32_t *parent;
static int find_or_add(key_t2 k, int add) {
    uint64_t i = hsh(k) & (cap - 1);
    while (slot[i] >= 0) {
        key_t2 o = keys[slot[i]];
        if (o.lo == k.lo && o.hi == k.hi) return slot[i];
        i = (i + 1) & (cap - 1);
    }
    if (!add) return -1;
    keys[nsub] = k; slot[i] = nsub; return nsub++;
}
static int uf_find(int x) { while (parent[x] != x) { parent[x] = parent[parent[x]]; x = parent[x]; } return x; }
static void uf_union(int a, int b) { a = uf_find(a); b = uf_find(b); if (a != b) parent[a < b ? b : a] = a < b ? a : b; }

static int dims[9000000];

/* enumerate all RREF bases with pivot sets of size d */
static void enum_rref(void) {
    for (int pivmask = 0; pivmask < 512; pivmask++) {
        int piv[9], d = 0;
        for (int p = 8; p >= 0; p--) if ((pivmask >> p) & 1) piv[d++] = p;
        /* free positions for row i: non-pivot bits below piv[i] */
        int freepos[9][9], nf[9], total = 0;
        for (int i = 0; i < d; i++) {
            nf[i] = 0;
            for (int q = 0; q < piv[i]; q++) if (!((pivmask >> q) & 1)) freepos[i][nf[i]++] = q;
            total += nf[i];
        }
        for (uint64_t m = 0; m < (1ULL << total); m++) {
            int b[9], used = 0;
            for (int i = 0; i < d; i++) {
                b[i] = 1 << piv[i];
                for (int j = 0; j < nf[i]; j++) if ((m >> (used + j)) & 1) b[i] |= 1 << freepos[i][j];
                used += nf[i];
            }
            int idx = find_or_add(pack(b, d), 1);
            dims[idx] = d;
        }
    }
}

int main(int argc, char **argv) {
    int ngen = (argc > 1 && strcmp(argv[1], "--no-transpose") == 0) ? 12 : 13;
    printf("generators used: %d (%s)\n", ngen, ngen == 13 ? "left+right transvections + transpose" : "control: no transpose");
    cap = 1ULL << 24; /* 16.7M slots > 2 x 8.3M subspaces */
    keys = malloc(sizeof(key_t2) * 9000000);
    slot = malloc(sizeof(int32_t) * cap); memset(slot, 0xff, sizeof(int32_t) * cap);
    enum_rref();
    printf("subspaces enumerated: %d\n", nsub);
    long per_dim[10] = {0};
    for (int i = 0; i < nsub; i++) per_dim[dims[i]]++;
    for (int d = 0; d <= 9; d++) printf("  dim %d: %ld subspaces\n", d, per_dim[d]);

    /* generators: transvections E = I + e_{ij}, i != j */
    int gens[6], ng = 0, I = (1 << 0) | (1 << 4) | (1 << 8);
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) if (i != j) gens[ng++] = I ^ (1 << (3 * i + j));

    parent = malloc(sizeof(int32_t) * nsub);
    for (int i = 0; i < nsub; i++) parent[i] = i;
    for (int s = 0; s < nsub; s++) {
        key_t2 k = keys[s]; int d = dims[s], b[9], img[9], cb[9];
        for (int i = 0; i < d; i++) { int bit = 9 * i; b[i] = bit < 54 ? (int)((k.lo >> bit) & 511) : (int)((k.hi >> (bit - 54)) & 511); }
        for (int g = 0; g < ngen; g++) {
            for (int i = 0; i < d; i++)
                img[i] = g < 6 ? mat_apply_left(gens[g], b[i]) : g < 12 ? mat_apply_right(gens[g - 6], b[i]) : transpose(b[i]);
            int dd = canon(img, d, cb);
            if (dd != d) { fprintf(stderr, "dimension changed: bug\n"); return 1; }
            int t = find_or_add(pack(cb, d), 0);
            if (t < 0) { fprintf(stderr, "image not found: bug\n"); return 1; }
            uf_union(s, t);
        }
    }
    long orb[10] = {0}, tot = 0;
    for (int i = 0; i < nsub; i++) if (uf_find(i) == i) { orb[dims[i]]++; tot++; }
    printf("orbits by dimension (dim 9 .. 0):");
    for (int d = 9; d >= 0; d--) printf(" %ld", orb[d]);
    printf("\ntotal orbits: %ld\n", tot);
    return 0;
}
