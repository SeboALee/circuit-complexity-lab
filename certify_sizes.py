"""
Certify the exact B2 sizes of all 222 NPN classes of 4-input Boolean functions.

For a class with claimed size s (from results/b2_size_4input_npn.json):
  - upper bound: find a circuit with s gates (SAT) and check it by simulation;
  - lower bound: for every g = 1 .. s-1, the CNF "a circuit with exactly g gates computes f"
    must be UNSAT, and the solver's DRUP proof must pass our own checker (proof_check.py).

Why every g and not only s-1: the encoding asks for exactly g gates with no degenerate and no
unused gates, so UNSAT at s-1 alone would not rule out smaller circuits.

Usage: python3 certify_sizes.py SHARD NUM_SHARDS
Prints one line per checked instance:  CERT <class> <g> <UNSAT|SAT> <verified?> <lemmas> <seconds>
and a final SUMMARY line. Classes are dealt round-robin after sorting by size (largest first),
so the slow size-7 classes are spread over the shards.

Trust base after this: the CNF encoding in circuit_sat.build_cnf (and its symmetry-breaking
rules, which are justified in that file), Python, and proof_check.py. Not trusted: the SAT solver.
"""

import json
import sys
import time

from pysat.solvers import Cadical153

from circuit_sat import build_cnf, evaluate, min_gates_lower_check, trivial_size0
from proof_check import check_unsat_proof


def truth_table(class_rep, num_rows=16):
    return tuple((class_rep >> row) & 1 for row in range(num_rows))


def certify_class(class_rep, claimed_size):
    tt = truth_table(class_rep)
    results = []
    all_ok = True

    if claimed_size == 0:
        ok = trivial_size0(4, tt)
        print("CERT %d 0 TRIVIAL %s 0 0.0" % (class_rep, ok), flush=True)
        return ok

    # upper bound: a circuit of the claimed size, checked by simulation
    start = time.time()
    circuit = min_gates_lower_check(4, tt, claimed_size)
    upper_ok = circuit is not None and evaluate(4, circuit) == tt
    print("CERT %d %d SAT %s 0 %.1f" % (class_rep, claimed_size, upper_ok, time.time() - start), flush=True)
    all_ok = all_ok and upper_ok

    # the function must not be trivial (else size 0, not claimed_size)
    if trivial_size0(4, tt):
        print("CERT %d 0 TRIVIAL-BUT-CLAIMED-%d False 0 0.0" % (class_rep, claimed_size), flush=True)
        return False

    # lower bound: every smaller gate count is UNSAT with a checked proof
    for gates in range(1, claimed_size):
        start = time.time()
        built = build_cnf(4, tt, gates)
        if built is None:
            # the encoding itself has no candidate circuits of this shape (no CNF to refute)
            print("CERT %d %d EMPTY-SHAPE True 0 0.0" % (class_rep, gates), flush=True)
            continue
        clauses = built[0]
        solver = Cadical153(bootstrap_with=clauses, with_proof=True)
        satisfiable = solver.solve()
        proof = solver.get_proof() if not satisfiable else None
        solver.delete()
        if satisfiable:
            print("CERT %d %d SAT-UNEXPECTED False 0 %.1f" % (class_rep, gates, time.time() - start), flush=True)
            all_ok = False
            continue
        ok, message = check_unsat_proof(clauses, proof)
        lemmas = sum(1 for line in proof if not line.startswith("d"))
        print("CERT %d %d UNSAT %s %d %.1f" % (class_rep, gates, ok, lemmas, time.time() - start), flush=True)
        if not ok:
            print("  FAILED: " + message, flush=True)
            all_ok = False
    return all_ok


def main():
    shard = int(sys.argv[1])
    num_shards = int(sys.argv[2])
    sizes = {int(k): v for k, v in json.load(open("results/b2_size_4input_npn.json")).items()}
    ordered = sorted(sizes.items(), key=lambda item: (-item[1], item[0]))
    mine = ordered[shard::num_shards]
    print("shard %d/%d: %d classes, sizes %s" % (shard, num_shards, len(mine), [s for _, s in mine]), flush=True)
    failures = []
    for class_rep, claimed in mine:
        if not certify_class(class_rep, claimed):
            failures.append(class_rep)
    print("SUMMARY shard %d: %d classes, %d failures %s" % (shard, len(mine), len(failures), failures), flush=True)
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
