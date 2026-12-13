# 04 — Certified exact circuit sizes of MOD3 (small n)

Status: **IN PROGRESS** (2026-12-11). Local compute only, no GitHub Actions (money rule).

## Statement
MOD3^{n,r}(x) = 1 iff x_1 + ... + x_n ≡ r (mod 3). size = minimum number of 2-input gates (B2:
any of the 16 binary gates; inputs and constants free).

Published values (Knuth, TAOCP Vol. 4 Fascicle 6 "Satisfiability", 2015, answer to exercise 480, found
with SAT solvers; as quoted in Kulikov & Slezkin, "SAT-based Circuit Local Improvement",
arXiv:2102.12579):

| n | r=0 | r=1 | r=2 |
|---|---|---|---|
| 3 | 3 | 4 | 4 |
| 4 | 7 | 7 | 6 |
| 5 | 10 | 9 | 10 |

Also size(MOD3^{6,0}) = 12. Knuth called n = 6, r ≠ 0 "still unknown"; the conjectured value
3n − 5 − [(n + r) ≡ 0 mod 3] = 13 is a proven upper bound (Kulikov–Slezkin, Theorem 1). The best
general lower bound for any symmetric function is 2.5n − O(1) (Stockmeyer). We found no later paper
settling n = 6, r ≠ 0 (search 2026-12-11; not exhaustive).

## Why this is worth doing (and its limits)
- It is a small-n exact result, not progress on asymptotic lower bounds; it cannot touch P vs NP and
  the barriers are irrelevant (finite computation).
- Value: published small exact values have been found by SAT runs whose UNSAT answers were never
  certified. Re-deriving them with checked DRUP proofs (our own checkers) turns them into verified facts,
  and exercises our tooling on harder instances than the 4-input table.

## Results so far (results/mod3/)
- n = 3, 4: all six values certified (upper bound circuits simulated; every smaller gate count refuted
  with a checked DRUP proof). They match Knuth's table.
- n = 5, r = 1 (claimed 9): upper bound (9-gate circuit) verified; refutations for g = 1..7 verified
  (g = 7: 151 s to solve, 2.46M proof lemmas, ~10 min to check). g = 8 NOT done: the background run was
  stopped while the session sat idle (background jobs do not survive a long pause here). It needs one
  uninterrupted run of roughly an hour or more; queue for a long interactive session.
- n = 5, r = 0, 2 (claimed 10) need g = 9 refutations: expected to be about 10x harder again; may not fit
  the 8 GB workspace with pysat (proofs are held in memory).

## Feasibility of the open case n = 6, r ≠ 0
Proving 13 means refuting g = 12 with 6 inputs. From the growth seen at n = 5 (about 10-15x per extra
gate), our current encoding cannot do this here. It would need a much stronger encoding (e.g. exploiting
the full symmetry of f, or the DAG-topology enumeration of Haaswijk et al.) and a solver writing proofs to
disk. Parked; do not start without a new idea for the encoding.

## 2026-12-13: g = 8 attempt and a tooling fix
- pysat's CaDiCaL writes the proof as **binary DRAT** to an unlinked temp file and flushes it only in
  get_proof(), which then loads the whole proof into Python. For g = 8 the binary proof passed 2.8 GB after
  ~1.5 h of solving (still growing ~11 MB/min), so get_proof() would very likely exhaust the 8 GB workspace.
- New `--stream` mode in certify_symmetric.py: flush, copy the trace by file descriptor, convert with the new
  streaming `drat_bin2text.c`, check with drup_check. Validated on n = 5, r = 1, g = 4, 5, 6: verified, with
  lemma counts identical to the old path (8,733 / 29,410 / 195,287).
- Use `--stream` for any further g = 8 / 9 run. A g = 8 solve needs well over 1.5 h uninterrupted.
