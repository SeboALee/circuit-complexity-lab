# Validation: exact B2 circuit sizes of all 4-input Boolean functions (2026-12-11)

Our SAT tool (`sat_sizes_4input_npn.py`, CaDiCaL via pysat; run 47995642595) computed the minimum
number of 2-input gates for each of the 222 NPN classes (`results/b2_size_4input_npn.json`).
Convention: all 16 two-input gates cost 1; inputs, constants and negations cost 0.
Expanded to all 65,536 functions (canonicalising each truth table under input permutation,
input negation and output negation):

| size | NPN classes | functions |
|---:|---:|---:|
| 0 | 2 | 10 |
| 1 | 2 | 60 |
| 2 | 5 | 456 |
| 3 | 20 | 2474 |
| 4 | 34 | 10624 |
| 5 | 75 | 24184 |
| 6 | 72 | 25008 |
| 7 | 12 | 2720 |

This matches, row for row (classes and functions), Table I of Soeken, Haaswijk, Testa,
Mishchenko, Amarù, Brayton, De Micheli, "Classifying Functions with Exact Synthesis"
(ISMVL 2017; https://si2.epfl.ch/demichel/publications/archive/2017/07965003.pdf), which reproduces
Knuth, TAOCP Vol. 4A §7.1.2. We checked against that published table, not remembered numbers.

Caveat: the lower bounds rest on UNSAT answers from CaDiCaL without proof certificates. The
exact match with an independently computed published table is strong evidence the encoding is
right; certified UNSAT (DRAT) remains the parked item in NEXT.md.

## Certification (in progress, 2026-12-11)
- Run 48714371766 (Python checker `proof_check.py`): 600 checks, all passed; 108 of 222 classes fully
  certified (every smaller gate count refuted by a checked DRUP proof, upper bound simulated), 0 failures.
  The 12 size-7 classes' 6-gate refutations did not finish within the 6-hour job limit, which blocked the
  remaining classes on those shards.
- New: `drup_check.c`, our own C forward-RUP checker (about 40x faster: a 200,016-lemma proof in 10.7 s
  versus 434 s in Python). It agreed with the Python checker on 280 random UNSAT instances and
  corrupted-proof variants, and rejects the same negative controls.
- Re-run with the C checker; the 12 heavy refutations each have their own shard.
- 2026-12-11, local run (GitHub Actions stopped starting jobs: the account's Actions billing/spending limit
  was reached): all 1,089 "light" tasks pass with the C checker (results/certify_local/shard_12..23.txt):
  every SAT upper bound simulated, every UNSAT refutation verified, for all 222 classes except the 12
  six-gate refutations of the size-7 classes. Those 12 are running locally, one at a time.
- 2026-12-11: the 12 heavy refutations (no 6-gate circuit for each size-7 class) are **verified**, using two
  extra symmetry-breaking rules (normal gates; greedy gate order), argued sound in `circuit_sat.build_cnf`'s
  docstring and cross-checked (identical minimum sizes with and without them on all 256 3-input functions
  and all 208 4-input classes of size 1..6). With the rules each refutation takes ~3 s to solve and ~5 s to
  check (proofs of 134k-169k lemmas); without them one ran for over an hour without finishing.
  Results: results/certify_local/shard_0..11.txt.

## Status: all 222 NPN classes certified
Every class: upper bound by a simulated circuit; lower bound by DRUP proofs, checked by our own checker,
for every smaller gate count (1,101 tasks, 0 failures). Trust base: the CNF encoding and its
symmetry-breaking rules (circuit_sat.py), drup_check.c / proof_check.py, Python. The SAT solver is no
longer trusted. The table equals Knuth's (via Soeken et al. 2017), so this also independently confirms
the published 4-input table. Adversarial review of the symmetry rules (subagent, 2026-12-11): **no soundness flaw found.** It checked
each restriction by argument (distinct predecessors, non-degenerate tables, output last with free output
negation, all gates used, rule (A) via increasing-order normalisation, rule (B) greedy order in the new
numbering, and that checking every g < s separately suffices). Computationally: an independent brute-force
enumeration of B2 circuits matches our SAT sizes on all 256 3-input functions with and without the strong
rules, and the set of functions satisfiable with exactly g gates (n = 3, g = 1..5) is identical with and
without the strong rules (1,280 instances). Residual notes: the strong rules are tested only up to g = 5
(n = 3) and a 40-function 4-input sample; at g = 6, n = 4 they rest on the written argument. Row indexing
(bit t of a row = input t) is shared by the encoding, the simulator check of every upper-bound circuit,
and the truth tables, and the final table matches Knuth's.
