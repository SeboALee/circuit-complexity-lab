# Task queue (do the top unchecked item)

- [x] Tooling: SAT exact-circuit solver, Lean export, Lean checks via GitHub Actions (2026-12-06)
- [x] Survey: write `ideas/00-landscape.md` (2026-12-06) — the main known approaches to P vs NP
      (circuit lower bounds, proof complexity, GCT, Williams' algorithms-to-lower-bounds
      / ACC0, hardness magnification, meta-complexity / MCSP, Kolmogorov approaches),
      what each achieved, which barrier stops it. Cite only papers actually found.
- [x] Track B: verify the current best explicit general-circuit lower bound
      (Li–Yang 2022, ~3.1n?) from the paper; summarize their method and where
      computer search could help, in `ideas/01-linear-lower-bounds.md`.
- [x] Track A: pick the most promising approach from the survey (likely hardness
      magnification or Williams' paradigm); write `ideas/02-*.md` with full
      barrier check before any attempt.
- [ ] Track B (top priority): read Mishra–Santhanam ECCC TR26-260 rev. 1 in full; map
      its case analysis; search whether anyone has machine-checked it. If not, plan a
      Lean/SAT check of its finite cases — a concrete, useful contribution.
- [ ] Track B: reproduce a known small gate-elimination case analysis with SAT to
      validate tooling for linear lower bound work.
- [ ] Track A: read Tell's 2025 lecture 11 open problems in full; pick one algorithmic-
      method target; literature-check recent attacks on it; write `ideas/03-*.md`.
- [x] First adversarial review pass on whatever is in `ideas/` so far.

## Parked (old circuit-table plan; tooling for Track B if needed)
- [ ] Independent RUP/DRUP proof checker (`proof_check.py`) for SAT lower bounds.
- [ ] Second, independently written SAT encoding; cross-check results.
- [ ] Exact sizes of all 3- and 4-input functions vs Knuth TAOCP 4A §7.1.2.
