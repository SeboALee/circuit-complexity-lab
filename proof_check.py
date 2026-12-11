"""
Independent DRUP proof checker (forward checking), written from scratch for this project.

Why: our SAT lower bounds ("no circuit with g gates computes f") rest on UNSAT answers.
A solver's word is not a proof. A DRUP proof is a list of clause additions and deletions;
the checker accepts only if every added clause follows from the current clause database by
unit propagation alone (the RUP property), and the empty clause is eventually derived
(or the final database is contradictory by unit propagation).

Soundness argument, in plain words:
- Every clause that passes the RUP check is implied by the clauses present at that time,
  hence by the original formula (deletions only remove clauses, never add facts).
- So if the empty clause passes, the original formula is unsatisfiable.
- Deletions are accepted without checking; removing clauses can only make later RUP checks
  harder, never easier, so this cannot make a false proof pass.

Proof format accepted (as produced by pysat's get_proof(), the same as text DRUP):
    "1 -2 3 0"     add clause (1 OR -2 OR 3)
    "d 1 -2 3 0"   delete clause
    "0"            the empty clause

Implementation: two-watched-literal unit propagation, rebuilt per check from a persistent
watch structure. Unit clauses are kept in a separate list and assigned first.
Long, plain code on purpose (owner preference: readable over short).
"""

import sys


class DrupChecker:
    def __init__(self, num_vars_hint=0):
        # clause storage: clause id -> list of literals (watched literals are positions 0 and 1)
        self.clauses = {}
        self.active = {}
        self.next_id = 0
        # watches: literal -> list of clause ids watching that literal
        self.watches = {}
        # unit clauses (length 1), as a dict literal -> count of active copies
        self.units = {}
        # clause lookup for deletions: sorted tuple -> list of ids
        self.by_key = {}
        self.empty_clause_present = False
        # statistics
        self.checked_lemmas = 0
        self.deleted = 0
        self.ignored_deletions = 0

    # ------------------------------------------------------------------ storage

    def _key(self, clause):
        return tuple(sorted(set(clause)))

    def add_clause(self, clause):
        """Add a clause to the database without checking (for the original formula)."""
        clause = list(dict.fromkeys(clause))  # remove duplicate literals, keep order
        # tautologies are always true; store nothing
        literal_set = set(clause)
        for lit in clause:
            if -lit in literal_set:
                return
        if len(clause) == 0:
            self.empty_clause_present = True
            return
        key = self._key(clause)
        if len(clause) == 1:
            self.units[clause[0]] = self.units.get(clause[0], 0) + 1
            self.by_key.setdefault(key, []).append(("unit", clause[0]))
            return
        cid = self.next_id
        self.next_id += 1
        self.clauses[cid] = clause
        self.active[cid] = True
        self.watches.setdefault(clause[0], []).append(cid)
        self.watches.setdefault(clause[1], []).append(cid)
        self.by_key.setdefault(key, []).append(("long", cid))

    def delete_clause(self, clause):
        key = self._key(clause)
        entries = self.by_key.get(key)
        if not entries:
            self.ignored_deletions += 1
            return
        kind, ref = entries.pop()
        if not entries:
            del self.by_key[key]
        if kind == "unit":
            self.units[ref] -= 1
            if self.units[ref] == 0:
                del self.units[ref]
        else:
            self.active[ref] = False
        self.deleted += 1

    # -------------------------------------------------------------- propagation

    def propagates_to_conflict(self, assumptions):
        """Assign all assumption literals and all unit clauses, then unit-propagate.
        Return True if a conflict is reached (some clause becomes false)."""
        value = {}  # variable -> True/False
        trail = []

        def lit_value(lit):
            v = value.get(abs(lit))
            if v is None:
                return None
            return v if lit > 0 else (not v)

        def assign(lit):
            current = lit_value(lit)
            if current is False:
                return False  # conflict
            if current is None:
                value[abs(lit)] = lit > 0
                trail.append(lit)
            return True

        for lit in assumptions:
            if not assign(lit):
                return True
        for lit in list(self.units.keys()):
            if not assign(lit):
                return True

        head = 0
        while head < len(trail):
            lit = trail[head]
            head += 1
            false_lit = -lit
            watch_list = self.watches.get(false_lit, [])
            new_watch_list = []
            index = 0
            conflict = False
            while index < len(watch_list):
                cid = watch_list[index]
                index += 1
                if not self.active[cid]:
                    continue  # lazily drop deleted clauses from watch lists
                clause = self.clauses[cid]
                # make sure the false literal is at position 1
                if clause[0] == false_lit:
                    clause[0], clause[1] = clause[1], clause[0]
                # if the other watched literal is true, clause is satisfied; keep watching
                if lit_value(clause[0]) is True:
                    new_watch_list.append(cid)
                    continue
                # look for a new literal to watch
                found = False
                for position in range(2, len(clause)):
                    if lit_value(clause[position]) is not False:
                        clause[1], clause[position] = clause[position], clause[1]
                        self.watches.setdefault(clause[1], []).append(cid)
                        found = True
                        break
                if found:
                    continue
                # no replacement: clause is unit (on clause[0]) or conflicting
                new_watch_list.append(cid)
                if not assign(clause[0]):
                    conflict = True
                    # keep remaining watches
                    new_watch_list.extend(watch_list[index:])
                    break
            self.watches[false_lit] = new_watch_list
            if conflict:
                return True
        return False

    # ------------------------------------------------------------------ checking

    def check_lemma(self, lemma):
        """RUP check: negating the lemma must propagate to a conflict."""
        self.checked_lemmas += 1
        return self.propagates_to_conflict([-lit for lit in lemma])


def parse_proof_line(line):
    parts = line.split()
    if not parts:
        return None, None
    is_delete = parts[0] == "d"
    if is_delete:
        parts = parts[1:]
    literals = [int(token) for token in parts]
    if not literals or literals[-1] != 0:
        raise ValueError("proof line does not end with 0: %r" % line)
    return is_delete, literals[:-1]


def check_unsat_proof(clauses, proof_lines, verbose=False):
    """Return (ok, message). ok is True only if the proof derives the empty clause by RUP steps."""
    checker = DrupChecker()
    for clause in clauses:
        checker.add_clause(clause)
    if checker.empty_clause_present:
        return True, "formula contains the empty clause"
    # formula may already be refuted by unit propagation
    for number, line in enumerate(proof_lines, start=1):
        is_delete, literals = parse_proof_line(line)
        if is_delete is None:
            continue
        if is_delete:
            checker.delete_clause(literals)
            continue
        if not checker.check_lemma(literals):
            return False, "lemma %d is not RUP: %s" % (number, line.strip())
        if len(literals) == 0:
            return True, "empty clause derived at line %d (%d lemmas checked, %d deletions)" % (
                number, checker.checked_lemmas, checker.deleted)
        checker.add_clause(literals)
    # no explicit empty clause: accept if the final database propagates to a conflict
    if checker.propagates_to_conflict([]):
        return True, "final database refuted by unit propagation (%d lemmas checked)" % checker.checked_lemmas
    return False, "proof ended without deriving a contradiction"


def read_dimacs(path):
    clauses = []
    current = []
    with open(path) as handle:
        for line in handle:
            line = line.strip()
            if not line or line[0] in "cp%":
                continue
            for token in line.split():
                value = int(token)
                if value == 0:
                    clauses.append(current)
                    current = []
                else:
                    current.append(value)
    return clauses


if __name__ == "__main__":
    if len(sys.argv) != 3:
        print("usage: python3 proof_check.py formula.cnf proof.drup")
        sys.exit(2)
    formula = read_dimacs(sys.argv[1])
    with open(sys.argv[2]) as handle:
        proof = handle.readlines()
    ok, message = check_unsat_proof(formula, proof)
    print("VERIFIED" if ok else "NOT VERIFIED", "-", message)
    sys.exit(0 if ok else 1)
