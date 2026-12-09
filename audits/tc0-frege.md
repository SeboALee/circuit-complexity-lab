# Audit: Uniform subexponential TC⁰-Frege refutations of CNFs (Uezato & Sonoda)

**Claim (main theorem, `thm_main_strong_depth`):** there are C₀ and C(·) such that every unsatisfiable
CNF F (n variables, L literal occurrences) has a PTK refutation of depth ≤ 4546 and size
≤ 2^(C₀·sparseExponent(L)) · (|F|+2)^C₀, and for width ≤ k also ≤ 2^(C(k)·g_k(n)) · (|F|+2)^C(k), with
sparseExponent(L) ≈ L / log₂log₂(L+4) (sub-exponential, beating the trivial 2^O(n) refutation by a
log log factor in the exponent). Uniform versions (Theorems A/B): one Turing machine outputs such a
refutation within the same time bound.
**Source:** arXiv:2612.06123; Lean development github.com/shosonoda/lean-cs, `tc0-subexp/`, audited at
public main cf28672 ("Publish 7629f2d", 4 Dec 2026), Lean 4.35.0, Mathlib v4.35.0; ~295k lines, 517 files.
Comparator challenge `comparator/Challenge.lean` (310 lines, 21 theorems) over definition modules
`TC0SubExp.Defs` + `TC0SubExp.Uniform.Defs` (~4k lines).
Prior check: authors' own Comparator run (2026-12-04) at **development commit 92cd523, not the public
commit**; Lean default kernel only; macOS with fake-landrun (no sandbox). No second kernel; no outside replay.
**Status: in progress (2026-12-09). Not peer review.**

## 1. Statement faithfulness (in progress — main theorem and proof system read)
- `PTK` (Defs/PTK.lean) is the Buss–Clote threshold sequent calculus: rules ax (A ⇒ A), top, bot
  (Tʲ of fewer than j formulas on the left), struct (weakening/contraction/exchange via list subset),
  negL/negR, cut, andL/andR, orL/orR (as Tᵐ_m and T¹_m), thrL/thrR (Tʲ⁺¹(q::p) split into Tʲ⁺¹(p) and
  q ∧ Tʲ(p)). Every rule is a local, mechanically checkable inference; no global "derive anything
  unsatisfiable" rule. Checked soundness of thrL/thrR by hand. ✓
- `IsDerivation`: each line is a clause sequent of F or the conclusion of one rule instance whose
  premises occur EARLIER (dag-like, standard Frege). `Refutation F`: such a derivation ending in the
  empty sequent. ✓
- Size = total number of symbol occurrences over all lines (+1 per line), a threshold connective with its
  indices counted as one symbol (standard); depth = max formula depth over all lines (negations count). ✓
  Note: thresholds j > list length are constant false, so the one-symbol convention hides no information.
- `thm_ptk_sound` (in the challenge) makes refutation non-vacuous: a PTK refutation implies unsatisfiable.
- Pending: CNF / Satisfiable / encLength / sparseExponent / g_k definitions; uniform-machine statements
  (`OutputsWithin`, encodings); adversarial review.

## 2. Findings so far
- **Documentation inconsistency (minor):** `Uniform/Compile/Laws.lean` module doc says 19 laws are
  "reported holes (`sorry` …)" and that `arithPackageGen` "is not a result before they are filled", but
  the file contains no `sorry` token outside comments (every `sorry` match in TC0SubExp/ is inside a
  comment). Apparently a stale docstring; the axiom check below is authoritative.
- **Public vs checked commit:** the authors' Comparator record names development commit 92cd523, while the
  public repo exposes a published snapshot (main cf28672 = "Publish 7629f2d"). We audit the public one.
- Paper says depth 4546; the library proves 4544 for the width form (stronger; noted by the authors).

## 3. Machine checks (running: Actions `audit-tc0-frege.yml`, run 48408087181, started 2026-12-09 21:20 UTC)
Build Challenge + Solution; `collectAxioms` on all 21 Comparator theorems; `leanchecker --fresh` with
planted-false-theorem control; lean4export + nanoda with control.

## 4. Significance
Proof complexity: bounded-depth threshold Frege refutations of every unsatisfiable CNF of size
2^O(L / log log L). Upper bound (proofs exist), not a lower bound; does not separate anything.
Super-polynomial lower bounds for TC⁰-Frege remain open; this result does not bear on NP vs coNP or P vs NP.
