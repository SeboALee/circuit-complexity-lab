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
