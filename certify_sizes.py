"""
Certify the exact B2 sizes of all 222 NPN classes of 4-input Boolean functions.

For a class with claimed size s (from results/b2_size_4input_npn.json):
  - upper bound: find a circuit with s gates (SAT) and check it by simulation;
  - lower bound: for every g = 1 .. s-1, the CNF "a circuit with exactly g gates computes f"
    must be UNSAT, and the solver's DRUP proof must pass our own checker (proof_check.py).

Why every g and not only s-1: the encoding asks for exactly g gates with no degenerate and no
unused gates, so UNSAT at s-1 alone would not rule out smaller circuits.

Usage: python3 certify_sizes.py SHARD NUM_SHARDS [CHECKER]   (CHECKER: python, or path to drup_check)
Prints one line per checked instance:  CERT <class> <g> <UNSAT|SAT> <verified?> <lemmas> <seconds>
and a final SUMMARY line. Classes are dealt round-robin after sorting by size (largest first),
so the slow size-7 classes are spread over the shards.

Trust base after this: the CNF encoding in circuit_sat.build_cnf (and its symmetry-breaking
rules, which are justified in that file), Python, and proof_check.py. Not trusted: the SAT solver.
"""

import json
import subprocess
import sys
import time

from pysat.solvers import Cadical153

from circuit_sat import build_cnf, evaluate, min_gates_lower_check, trivial_size0
from proof_check import check_unsat_proof


def truth_table(class_rep, num_rows=16):
    return tuple((class_rep >> row) & 1 for row in range(num_rows))


def check_proof(clauses, proof, checker):
    """Return (ok, message) from the chosen checker: 'python' (proof_check.py) or a path to the
    compiled drup_check binary (drup_check.c). Both are our own code."""
    if checker == "python":
        return check_unsat_proof(clauses, proof)
    num_vars = max(abs(lit) for clause in clauses for lit in clause)
    with open("/tmp/certify.cnf", "w") as handle:
        handle.write("p cnf %d %d\n" % (num_vars, len(clauses)))
        for clause in clauses:
            handle.write(" ".join(str(lit) for lit in clause) + " 0\n")
    with open("/tmp/certify.drup", "w") as handle:
        for line in proof:
            handle.write(line.strip() + "\n")
    result = subprocess.run([checker, "/tmp/certify.cnf", "/tmp/certify.drup"], capture_output=True, text=True)
    return result.returncode == 0, result.stdout.strip()


def task_list(sizes):
    """All checks as tasks: (class, gates, kind). kind 'SAT' = upper bound at the claimed size,
    'UNSAT' = no circuit with that many gates, 'TRIVIAL' = size-0 class."""
    tasks = []
    for class_rep, claimed in sorted(sizes.items()):
        if claimed == 0:
            tasks.append((class_rep, 0, "TRIVIAL"))
            continue
        tasks.append((class_rep, claimed, "SAT"))
        for gates in range(1, claimed):
            tasks.append((class_rep, gates, "UNSAT"))
    return tasks


def run_task(class_rep, gates, kind, checker, strong_symmetry=False):
    tt = truth_table(class_rep)
    start = time.time()
    if kind == "TRIVIAL":
        ok = trivial_size0(4, tt)
        print("CERT %d 0 TRIVIAL %s 0 0.0" % (class_rep, ok), flush=True)
        return ok
    if kind == "SAT":
        circuit = min_gates_lower_check(4, tt, gates)
        ok = circuit is not None and evaluate(4, circuit) == tt and not trivial_size0(4, tt)
        print("CERT %d %d SAT %s 0 %.1f" % (class_rep, gates, ok, time.time() - start), flush=True)
        return ok
    built = build_cnf(4, tt, gates, strong_symmetry)
    if built is None:
        print("CERT %d %d EMPTY-SHAPE True 0 0.0" % (class_rep, gates), flush=True)
        return True
    clauses = built[0]
    solver = Cadical153(bootstrap_with=clauses, with_proof=True)
    satisfiable = solver.solve()
    proof = solver.get_proof() if not satisfiable else None
    solver.delete()
    if satisfiable:
        print("CERT %d %d SAT-UNEXPECTED False 0 %.1f" % (class_rep, gates, time.time() - start), flush=True)
        return False
    solve_seconds = time.time() - start
    ok, message = check_proof(clauses, proof, checker)
    lemmas = sum(1 for line in proof if not line.startswith("d"))
    label = "UNSAT-STRONG" if strong_symmetry else "UNSAT"
    print("CERT %d %d %s %s %d %.1f (solve %.1f)" % (class_rep, gates, label, ok, lemmas, time.time() - start, solve_seconds), flush=True)
    if not ok:
        print("  FAILED: " + message, flush=True)
    return ok


def main():
    shard = int(sys.argv[1])
    num_shards = int(sys.argv[2])
    checker = sys.argv[3] if len(sys.argv) > 3 else "python"
    sizes = {int(k): v for k, v in json.load(open("results/b2_size_4input_npn.json")).items()}
    tasks = task_list(sizes)
    # The heaviest tasks (no 6-gate circuit for a size-7 class) each get a shard of their own;
    # everything else is dealt round-robin over the remaining shards.
    heavy = [t for t in tasks if t[2] == "UNSAT" and sizes[t[0]] == 7 and t[1] == 6]
    light = [t for t in tasks if t not in heavy]
    if shard < len(heavy):
        mine = [heavy[shard]]
    else:
        mine = light[shard - len(heavy)::num_shards - len(heavy)]
    print("shard %d/%d: %d tasks, checker %s" % (shard, num_shards, len(mine), checker), flush=True)
    # Heavy tasks use the stronger symmetry rules (A) and (B) of circuit_sat.build_cnf: without them a
    # single 6-gate refutation ran for over an hour; with them it takes seconds. The rules are justified
    # in build_cnf's docstring and cross-checked on every class of size <= 6 (same sizes either way).
    failures = [t for t in mine if not run_task(t[0], t[1], t[2], checker, strong_symmetry=(t in heavy))]
    print("SUMMARY shard %d: %d tasks, %d failures %s" % (shard, len(mine), len(failures), failures), flush=True)
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
