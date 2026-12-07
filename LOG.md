# Research log

## 2026-12-06 — setup
- Wrote `circuit_sat.py`: SAT encoding of "f has a B2 circuit with exactly g gates"
  (selection vars per gate input pair, 4 truth-table vars per gate, value vars per
  input row; forbids constant/degenerate gates; every non-output gate must be used).
  Minimizer tries g = 1, 2, … so the first SAT gives an exact minimum (all smaller g UNSAT).
- Solver: CaDiCaL 1.5.3 via python-sat.
- Sanity test (`test1.py`): XOR2=1, AND3=2, PAR3=2, MAJ3=4, PAR4=3 — all match the
  expected values, each in under 0.1 s. Every circuit re-simulated correctly.
- MAJ5 (5 inputs) did not finish within ~4 minutes. Encoder needs symmetry breaking
  before 5-input functions are practical.
