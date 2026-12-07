# Audit: (17/7 − o(1))n circuit lower bound for binary-encoded 3-SAT

**Claim:** Yianni & Allahyar, arXiv:2611.30887. For the binary encoding F_w of 3-SAT
(m = 2^w − 1 clauses and variables, each literal w identifier bits + 1 sign bit,
n = 3m(w+1) input bits), every B2 circuit has size ≥ (17/7)n − O(n log log n / log n).
**Lean package:** Zenodo 10.5281/zenodo.23925452, `lean_proofs_17_7.zip`
(sha256 0939fea0…d75a), Lean 4.35.0, Mathlib 56a00585. All 214 files match the package's
own SHA256SUMS.txt (checked 2026-12-06). No `sorry` and no `axiom` declarations in source.
**Status (2026-12-07): audit complete. Verdict: CONFIRMED as formally stated by independent
kernel replay (control validated, see below), with a material size caveat (§2). Not peer review;
expert review of the mathematics still needed for acceptance.**

## 1. Statement faithfulness (DONE, by reading the definitions)
Main theorems: `Credit/TwoLevel/ManuscriptTheorem.lean`
(`paper_finite_ceiling_bound`, `paper_logarithmic_bound_graph_equations`,
`paper_finite_ceiling_bound_graph_equations`).
- Circuit model (`SatLowerBound/Circuit.lean`, `Gates.lean`): straight-line program; each gate
  is any of the 16 two-input tables (`Table` = 4 bits), reads any two available signals,
  unbounded fan-out; size = number of gates (degenerate constant/unary gates also count; since removing them
  never increases size, this is equivalent to standard B2). Output may be any signal. ✓
  The graph-equation versions also cover arbitrary labelled acyclic networks, proved
  equivalent via `toOrdered`.
- Function (`SatLowerBound/Encoding.lean`): `satFunction w x = decide (Valid ∧ ∃ assignment
  satisfying every clause)`; identifier 0 is invalid (forces output 0); identifiers range over
  1..m exactly (w bits, m = 2^w − 1, so no out-of-range case exists); sign bit negates.
  Coordinates are a bijective row-major packing; identifier = w low bits little-endian, sign =
  bit w, all w+1 bits used; variable v ↦ index v−1 (no off-by-one). Consistent with the
  arXiv HTML's description of Def. 2.1 (not compared line-by-line with the PDF).
  Scope: this exact convention (total function, ID 0 invalid, exactly m clauses over m vars). ✓
- Inputs: exactly `inputBits w = 3·(2^w − 1)·(w + 1)` = n. ✓
- Graph-equation versions: the hypothesis is a genuine "computes" condition — consistent gate
  assignments are unique (`consistent_unique`, NetworkSemantics.lean), acyclicity is real
  (TransGen-irreflexive), and compilation keeps gate count. ✓
- Side conditions: the logarithmic theorem requires w ≥ 32. Also present but not listed above:
  `seventeen_sevenths_epsilon` (AsymptoticFidelity.lean), the 17/7 − ε form.
- No `sorry`, `axiom`, `native_decide` or `implemented_by` in the source (grep).

## 2. Caveat found: the headline constant only applies at astronomically large n
Not an error (the claim is explicitly asymptotic, "− o(1)"), but material for anyone
reading "17/7 ≈ 2.43n":
- The logarithmic theorem's bound (17/7)n − 70·n·log log n/log n is **negative (vacuous)
  until log₂ n ≈ 225**, i.e. n ≈ 2^225.
- The finite theorem (eq. 5), optimized over its parameters r, k (our computation):

  | w | log₂ n | best bound / n |
  |---|---|---|
  | 16 | 21.7 | 1.13 |
  | 20 | 26.0 | 1.28 |
  | 32 | 38.6 | 1.63 |
  | 64 | 71.6 | 1.96 |
  | 100 | 108 | 2.09 |
  | 200 | 209 | 2.24 |

  (For w ≤ 9 no admissible (r, k) exists; at w = 10 the bound is 0.857n, below n.
  The bound first exceeds 2n at w = 72, log₂ n ≈ 79.8.)
  So for every input size that could physically exist, the proven bound is below ~2.1n,
  and exceeds 2n only beyond n ≈ 2^80. Prior explicit B2 bounds (3n, 3.1n, 4n preprint) are
  for functions in P, not for this SAT encoding, so this does not contradict novelty claims.

## 3. Remaining (in progress)
- **Independent rebuild + kernel replay: PASSED** (GitHub Actions run 47747881431,
  2026-12-07 04:14–04:33 UTC, ubuntu-latest, Lean 4.35.0 via elan, Mathlib cache):
  all package files match SHA256SUMS; 0 `sorry`, 0 `axiom` declarations; `lake build Credit`
  (3270 jobs) and `lake build SatLowerBound Audit` succeed; package audits print
  AXIOM AUDIT PASSED for all listed theorems; our own `#print axioms` on the three main
  theorems: only [propext, Classical.choice, Quot.sound]; `#check` confirms the statement
  as read in §1; `leanchecker --fresh Credit.TwoLevel.ManuscriptTheorem` exited 0 silently after ~6.5 min.
  This is meaningful: the negative control below shows `--fresh` on Lean 4.35.0 rejects a
  planted false theorem even two imports away.
- Adversarial review of §1–§2: DONE (separate subagent). No correctness errors; numbers
  reproduced exactly; 4 precision fixes applied.
- Not checked: whether external cited results the paper relies on are formalized
  (if the build passes with standard axioms only, they are, inside the closure).

## Kernel-replay control (2026-12-07, runs 47765972819 and 47766664758)
Standalone job `leanchecker-control.yml`, on Lean v4.34.1 AND v4.35.0: module `NegA` plants
`NegA.bad : False` with kernel checking skipped (`debug.skipKernelTC`); `NegImportA` imports it;
`NegHop2` imports `NegImportA` (two hops). Results, identical on both versions:
- `leanchecker NegImportA`, `leanchecker NegHop2` (imports trusted): exit 0 — the false theorem slips through.
- `leanchecker --fresh NegImportA` and `--fresh NegHop2`: exit 1, "(kernel) declaration type mismatch, 'NegA.bad'".
- `#print axioms NegA.bad` printed "does not depend on any axioms" — axiom printing alone cannot detect this.
Conclusion: `leanchecker --fresh M` re-runs the kernel on the full transitive import closure of M;
a silent exit 0 means every declaration in that closure passed the kernel.

Shared trust: same Lean kernel implementation as the authors; Mathlib from the community cache
at the package's pinned rev 56a00585. No second kernel run by us.
