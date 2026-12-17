# Audit: Lean formalization of a proof of the Aaronson–Ambainis conjecture (Turturean / PSI)

Status: **Verdict: CONFIRMED as formally stated by the Lean kernel (`leanchecker --fresh`), standard axioms,
term-level statement check against the arXiv wording. Second-kernel (nanoda) coverage UNVERIFIED — see §5a; a rerun
with an export coverage check was dispatched 2026-12-17.** See §6 for scope. Not related to P vs NP directly (quantum vs classical query complexity).

## 1. Claim
- Paper: D. Turturean (PSI), "A proof of the Aaronson–Ambainis conjecture", arXiv:2611.09773 (title/abstract seen in
  search results only; we read the repo's README and Lean sources, not the paper). AI-produced per the repo's own
  disclosure ("The proof, the paper and the formalization were produced by AI models").
- Lean artifact: github.com/physical-superintelligence/aaronson-ambainis at
  2a6ceaef872ae993708950f951989134084b851a (single commit "Initial commit"). Lean v4.33.0, Mathlib v4.33.0
  (manifest rev db584cd6…), 85 .lean files under AaronsonAmbainis/.
- Expert engagement already exists (search snippets, 2026-12-17; not read in full): an exposition, arXiv:2611.11626
  (also guyblanc.github.io/AA_Exposition.pdf), and "A short proof of the Aaronson-Ambainis Conjecture via the
  completion framework", arXiv:2611.12795, which uses only "a special case of [Turturean's] certificate
  inequality, for which we provide a self-contained proof". So the mathematics is already being checked by
  experts; our contribution is only an independent machine replay and statement check.

## 2. The conjecture as printed (verified this session)
Aaronson–Ambainis, arXiv:0911.0996v3, Conjecture 6 (read from the arXiv PDF via Firecrawl, 2026-12-17):
"Let p : ℝ^N → ℝ be a polynomial of degree d. Suppose that 0 ≤ p(X) ≤ 1 for all X ∈ {0,1}^N, and
E_{X∈{0,1}^N}[(p(X) − E[p])²] ≥ ε. Then there exists an i such that Inf_i[p] ≥ (ε/d)^{O(1)}", with
Inf_i[p] := E_{X∈{0,1}^N}[(p(X) − p(X^i))²], X^i = X with the i-th bit flipped. (No 1/4 factor in Inf, no
factor in the variance.) The repo's quotation matches this wording. The ToC journal version (Conj. 1.7) was not read.

## 3. Exact formal statements (AaronsonAmbainis/Conjecture.lean, imports only Mathlib; read in full)
- `PrintedConjecture`: ∀ N d, ∀ p : MvPolynomial (Fin N) ℝ, totalDegree p ≤ d → (∀ X : Fin N → Bool,
  0 ≤ p(X) ≤ 1 with true↦1, false↦0) → ∀ ε > 0, (Σ_X (p(X) − (Σ_Y p(Y))/2^N)²)/2^N ≥ ε →
  ∃ i, (Σ_X (p(X) − p(update X i (!X i)))²)/2^N ≥ (ε/d)^7.
  Proved as `AaronsonAmbainis.aaronson_ambainis` (Main.lean).
- `ExplicitBound` (same, bound 8√15/(125π⁴)·ε^{5/2}/d⁶, real power) — `aaronson_ambainis_explicit`.
- `ExplicitBoundPM` (±1 cube, |p| ≤ 1, Inf with the ((·)/2)² normalisation, bound √15/(500π⁴)·ε^{5/2}/d⁶)
  — `aaronson_ambainis_pm`.
- `FbsDegreeBound → ExplicitBoundImproved` (Agarwal–Ben-David Thm 1.7 as an explicit hypothesis, not proved) —
  `aaronson_ambainis_of_fbsDegreeBound`. Conditional; not part of the headline.

Reading (ours + adversarial subagent): `PrintedConjecture` is a faithful, if anything stronger, formalization:
total degree ≤ d covers "degree d" and also non-multilinear polynomials; a fixed exponent 7 instantiates O(1)
(and since ε/d ≤ 1/4 it also implies the reading with a constant factor); ε ≤ variance is allowed. Edge cases:
d = 0 or N = 0 force variance 0, so Lean's x/0 = 0 never matters. Not vacuous: N = 1, d = 1, p = X₀, ε = 1/4
satisfies the hypotheses (Inf₀ = 1). `ExplicitBoundPM` matches the ±1 form: under f = 2p − 1, Var ×4, Inf
unchanged, and √15/(500π⁴)·4^{5/2} = 8√15/(125π⁴) (subagent, Python). Explicit bound ⇒ (ε/d)^7 because
c·d·ε^{−4.5} ≥ c·4^{4.5} ≈ 1.30 > 1 for ε ≤ 1/4, d ≥ 1.

## 4. Our term-level statement check (audits/aa/statement_check.lean)
Our own restatement of Conjecture 6 with our helper definitions (`ev01`, `E01`, `var01`, `inf01`, and a bit flip
`flipBit` written without `Function.update`, with a proof that it equals `Function.update X i (!X i)`), closed by
`AaronsonAmbainis.aaronson_ambainis`. Caveat (reviewer): only the flip is written independently; ev/E/var/inf
use the same encoding choices as the authors (true↦1, /2^N, totalDegree), so the check shows "our reading of
the printed conjecture = their statement", and its value rests on §2–3's comparison with the arXiv wording.

## 5. Machine replay (our run)
audit-generic.yml run 49983196645 (one job, ~25 min, dispatched once, 2026-12-17 05:22 UTC; public repo so runner
time is not billed). Log: results/aa-replay-49983196645.log.
- Checked out 2a6ceaef…; source scan: `sorry` only in AaronsonAmbainis/ (4 = the unimported comparator challenge)
  and verification/ (controls); one `axiom` line, in verification/control (the authors' own negative control).
- `lake build AaronsonAmbainis`: success (8790 jobs, 1 m 53 s; Mathlib oleans from the Mathlib cache, which the
  `--fresh` replay below re-checks).
- Our `collectAxioms`: all four theorems [propext, Classical.choice, Quot.sound]; non-standard list empty.
- Statement check (§4): elaborated ("EXTRA STATEMENT CHECK ELABORATED"); `AuditAA.conj6_exp7` depends on
  [propext, Classical.choice, Quot.sound] (read by us in the log).
- Planted-false control: leanchecker NegImportA exit 0 (as expected), `--fresh` exit 1 (rejected, as expected).
- `leanchecker --fresh AuditGeneric` (Lean core + Mathlib + project + our check, from an empty environment):
  exit 0, 15 m 51 s, 8.5 GB peak.
- nanoda (second kernel, Rust, commit 7aa17cf) on the lean4export (v4.33.0 tag) of the four theorems' closure:
  "Checked 46962 declarations with no errors", exit 0; permitted axioms only the standard three, hard error
  otherwise. nanoda on the planted-false export: panic, exit 101 (rejected, as expected).
  (The nanoda export is meant to cover the four theorems, not our AuditAA check; the latter is covered by leanchecker only.)

## 5a. Open problem with the nanoda evidence (verdict reviewer, Critical)
nanoda checked 46,962 declarations from a 292 MB export here, and 46,966 from a 297 MB export in the unrelated
Online Steiner Forest audit (results/osf-replay-49712894857.log). Two very different projects giving closures within
4 declarations of each other is implausible; possible causes: lean4export ignoring the names after `--`, nanoda's
count meaning something else, or a mostly shared base. The log never shows the AaronsonAmbainis declarations inside
main.ndjson. Until that is shown, the nanoda result is NOT counted as evidence for this audit (and the same doubt
applies to earlier audits' nanoda results, see NEXT.md). audit-generic.yml now prints per-theorem coverage counts
of the export; rerun dispatched (see LOG).

## 6. Verdict
**CONFIRMED as formally stated (2026-12-16 Pacific / 12-17 UTC), one kernel.** The four theorems of Main.lean at
commit 2a6ceae, and our check, typecheck in the Lean kernel replayed from an empty environment
(`leanchecker --fresh`, which re-checks the downloaded Mathlib oleans' declarations but not that they match
Mathlib's source; our control shows `--fresh` rejects a bad declaration in an imported module) using only the
standard axioms. The nanoda second-kernel result is pending a coverage check (§5a), and `aaronson_ambainis` proves our own transcription of Aaronson–Ambainis
Conjecture 6 (arXiv:0911.0996v3 wording, verified) with exponent 7: Inf_i[p] ≥ (ε/d)^7.
Scope: (1) a statement about the formal objects (MvPolynomial over ℝ, total degree, uniform sums over Fin N → Bool),
which we and the reviewer read as a faithful, slightly stronger form of the printed conjecture; (2) the
improved-constant theorem is conditional on Agarwal–Ben-David Thm 1.7 (an explicit hypothesis);
(3) we did not read the paper or check the mathematics by hand, and trust Lean/Mathlib's kernel-level
foundations (the kernel checks elaborated terms produced by the same toolchain). Consistent with independent expert
follow-ups already public (§1), which we did not read in full. Bearing on P vs NP: none directly; it concerns
quantum vs classical query complexity (Aaronson–Ambainis Theorem 7 consequences).

## 7. What was not done
- The paper (arXiv:2611.09773) and the two expert follow-ups were not read; no mathematical check of the proof.
- No source-level read of the 85 proof files beyond a keyword scan (sorry/axiom/native_decide/implemented_by/
  extern/unsafe/opaque/set_option/macro/elab/syntax/notation: only hits in comments, and `sorry` only in the
  unimported Comparator/Challenge.lean). Kernel replay is what carries the weight, not this scan.
- Comparator (`lake comparator --paranoid`) not run by us (audit-comparator.yml needs Lean ≥ v4.35.0; this is 4.33.0).
- Optional: our own small counterexample search (subagent: scipy SLSQP, n ≤ 4, 150 restarts; min of
  Inf_max·d⁶/Var^{5/2} was 32 at d = 1, ≥ 1024 at d = 2, vs c ≈ 0.0025) — local search, says nothing asymptotic.

## 8. Adversarial review log
Subagent (did not write the statement check), 2026-12-17: no Critical. High: (1) conjecture wording only from
the authors' quote → fixed, verified from arXiv v3 PDF (§2); (2) `#print axioms` on our check only prints, does
not fail → handled by reading the output (§5) and the workflow's hard non-standard-axiom filter on the four
theorems. Medium: (3) check only partly independent → stated in §4; (9) all risk is in the proof, so the verdict
must rest on the replay. Low: typecheck risks small (it elaborated), statements faithful, arithmetic correct.

Second subagent (verdict + log), 2026-12-17: Critical — nanoda export coverage unshown, near-identical decl counts
with the OSF audit (§5a; verdict downgraded to one kernel, rerun dispatched). High — "two independent kernels"
overclaim (shared oleans, lean4export trusted, our check only in leanchecker) → reworded. Medium — `--fresh` scope
vs Mathlib cache, control only covers imported modules → stated in §6. Low — Mathlib version/manifest rev and the
identity of the 4 `sorry` hits come from our local clone, not the CI log; "8.5 GB" = 8,520,452 KB.
