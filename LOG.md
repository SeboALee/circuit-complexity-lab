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

## 2026-12-06 — adopted methods from major AI-assisted math results
- Reviewed FunSearch, AlphaEvolve (arXiv:2509.18057), DeepMind formal proof search
  on Erdős problems (arXiv:2605.22763, 2601.22401) and OpenAI's Navier–Stokes post.
  Common core: creative generator + strict automatic verifier; parallel variants;
  speed up the verifier; literature check against rediscovery; human review.
- Added a "Method" section to CLAUDE.md and new NEXT.md items: proof-checked UNSAT
  lower bounds, multiprocessing, FunSearch-style upper-bound search.
- Checked: pysat Glucose4 emits DRUP proofs (`with_proof=True`). Machine has 2 cores.
- Not available: installing Lean via its installer script and fetching drat-trim
  were blocked in this environment. Plan: write a small independent RUP checker
  in Python instead; Lean only with owner's approval.

## 2026-12-06 — Lean added (owner approved the download)
- Installed official Lean 4.35.0 (Linux release, ~594 MB) in the interactive session only.
- New `lean_export.py`: writes each found circuit to `lean/<NAME>.lean` with a theorem,
  proved by `decide`, that the circuit computes the target truth table on every input.
- Lean 4.35.0 accepted all five: XOR2 (1 gate), AND3 (2), PAR3 (2), MAJ3 (4), PAR4 (3).
  This independently checks UPPER bounds only; lower bounds still rely on SAT.
- Lean is NOT available in scheduled runs (download needs owner approval each time).
  Scheduled runs should still export Lean files; they get checked in interactive sessions.

## 2026-12-06 — Lean CI
- Added GitHub Actions workflow `lean-check.yml` (owner approved). First run: success, 40 s, all 5 Lean proofs pass on GitHub's servers.

## 2026-12-06 — project refocused on P vs NP itself
- Owner chose to attempt P vs NP directly (Millennium Prize). Clay bar: qualifying publication, 2-year wait, general acceptance.
- New brief: barrier checks, literature checks, adversarial review, Lean for finite lemmas, no public claims.
- Two tracks: A = main problem, B = improve explicit linear circuit lower bounds (realistic, publishable).
- Circuit-size tooling kept for Track B.
