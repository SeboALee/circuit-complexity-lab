"""
Certified exact B2 circuit sizes of small symmetric functions, compared with published values.

Target (published, Knuth, TAOCP Vol. 4 Fascicle 6 "Satisfiability" (2015), answer to exercise 480,
as quoted in Kulikov & Slezkin, "SAT-based Circuit Local Improvement", arXiv:2102.12579):
    size(MOD3^{n,r}), where MOD3^{n,r}(x) = 1 iff x_1 + ... + x_n = r (mod 3):
        n=3: 3 4 4     n=4: 7 7 6     n=5: 10 9 10      (r = 0, 1, 2)
    and size(MOD3^{6,0}) = 12; n = 6, r != 0 was reported open there.

Method, per (n, r):
  - upper bound: a circuit with the claimed number of gates (SAT), checked by simulation;
  - lower bound: for every g = 1 .. claimed-1, the CNF of circuit_sat.build_cnf (with the strong
    symmetry rules, argued sound in its docstring and reviewed) is UNSAT, and the DRUP proof passes
    our own checker drup_check.c.

Usage: python3 certify_symmetric.py N R CLAIMED [DRUP_CHECKER] [--lower-only G] [--stream]
  --stream: copy the solver's proof file to disk instead of loading it into Python (big proofs).
Output lines: CERT n r g kind verified lemmas seconds
"""

import os
import shutil
import subprocess
import sys
import time

from pysat.solvers import Cadical153

from circuit_sat import build_cnf, evaluate, min_gates_lower_check, trivial_size0


def mod3_table(n, r):
    rows = []
    for row in range(2 ** n):
        ones = bin(row).count("1")
        rows.append(1 if ones % 3 == r else 0)
    return tuple(rows)


def write_and_check(clauses, proof, checker, tag):
    num_vars = max(abs(lit) for clause in clauses for lit in clause)
    cnf_path = "/tmp/sym_%s.cnf" % tag
    proof_path = "/tmp/sym_%s.drup" % tag
    with open(cnf_path, "w") as handle:
        handle.write("p cnf %d %d\n" % (num_vars, len(clauses)))
        for clause in clauses:
            handle.write(" ".join(str(lit) for lit in clause) + " 0\n")
    with open(proof_path, "w") as handle:
        for line in proof:
            handle.write(line.strip() + "\n")
    result = subprocess.run([checker, cnf_path, proof_path], capture_output=True, text=True)
    return result.returncode == 0, result.stdout.strip()


def stream_and_check(solver, clauses, checker, tag, converter="/tmp/drat_bin2text"):
    """Like write_and_check, but copies the solver's proof file to disk without loading it into
    Python (needed for multi-GB proofs, 2026-12-13). Call after solve() and before delete()."""
    num_vars = max(abs(lit) for clause in clauses for lit in clause)
    cnf_path = "/tmp/sym_%s.cnf" % tag
    proof_path = "/tmp/sym_%s.drup" % tag
    with open(cnf_path, "w") as handle:
        handle.write("p cnf %d %d\n" % (num_vars, len(clauses)))
        for clause in clauses:
            handle.write(" ".join(str(lit) for lit in clause) + " 0\n")
    import pysolvers  # pysat's C extension (top-level module)
    pysolvers.flushpr(solver.prfp)          # pysat buffers the binary DRAT trace until flushed
    binary_path = proof_path + ".bin"
    shutil.copyfile("/proc/self/fd/%d" % solver.prfile.fileno(), binary_path)
    conv = subprocess.run([converter, binary_path, proof_path], capture_output=True, text=True)
    os.remove(binary_path)
    if conv.returncode != 0:
        return False, "converter: " + conv.stderr.strip(), 0
    lemmas = 0
    with open(proof_path, "rb") as handle:
        for line in handle:
            if not line.startswith(b"d"):
                lemmas += 1
    result = subprocess.run([checker, cnf_path, proof_path], capture_output=True, text=True)
    return result.returncode == 0, result.stdout.strip(), lemmas


def certify(n, r, claimed, checker, only_gates=None, stream=False):
    tt = mod3_table(n, r)
    tag = "%d_%d" % (n, r)
    all_ok = True
    if trivial_size0(n, tt):
        print("CERT %d %d 0 TRIVIAL True 0 0.0" % (n, r), flush=True)
        return claimed == 0
    if only_gates is None:
        start = time.time()
        circuit = min_gates_lower_check(n, tt, claimed)
        ok = circuit is not None and evaluate(n, circuit) == tt
        print("CERT %d %d %d SAT %s 0 %.1f" % (n, r, claimed, ok, time.time() - start), flush=True)
        if ok:
            print("  circuit: %s" % (circuit,), flush=True)
        all_ok = all_ok and ok
        gate_counts = range(1, claimed)
    else:
        gate_counts = [only_gates]
    for gates in gate_counts:
        start = time.time()
        built = build_cnf(n, tt, gates, strong_symmetry=True)
        if built is None:
            print("CERT %d %d %d EMPTY-SHAPE True 0 0.0" % (n, r, gates), flush=True)
            continue
        clauses = built[0]
        solver = Cadical153(bootstrap_with=clauses, with_proof=True)
        satisfiable = solver.solve()
        streamed = None
        if not satisfiable and stream:
            streamed = stream_and_check(solver, clauses, checker, tag)
        proof = None if (satisfiable or stream) else solver.get_proof()
        solver.delete()
        solve_seconds = time.time() - start
        if satisfiable:
            print("CERT %d %d %d SAT-UNEXPECTED False 0 %.1f" % (n, r, gates, solve_seconds), flush=True)
            all_ok = False
            continue
        if streamed is not None:
            ok, message, lemmas = streamed
        else:
            ok, message = write_and_check(clauses, proof, checker, tag)
            lemmas = sum(1 for line in proof if not line.startswith("d"))
        print("CERT %d %d %d UNSAT-STRONG %s %d %.1f (solve %.1f)" % (n, r, gates, ok, lemmas, time.time() - start, solve_seconds), flush=True)
        if not ok:
            print("  FAILED: " + message, flush=True)
            all_ok = False
    return all_ok


if __name__ == "__main__":
    n, r, claimed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    checker = sys.argv[4] if len(sys.argv) > 4 and not sys.argv[4].startswith("--") else "/tmp/drup_check"
    only = None
    if "--lower-only" in sys.argv:
        only = int(sys.argv[sys.argv.index("--lower-only") + 1])
    ok = certify(n, r, claimed, checker, only, stream="--stream" in sys.argv)
    print("SUMMARY n=%d r=%d claimed=%d %s" % (n, r, claimed, "OK" if ok else "FAILED"), flush=True)
    sys.exit(0 if ok else 1)
