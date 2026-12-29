# Audit: Uniform subexponential TC⁰-Frege refutations of CNFs (Uezato & Sonoda)

**Claim (main theorem, `thm_main_strong_depth`):** there are C₀ and C(·) such that every unsatisfiable
CNF F (n variables, L literal occurrences) has a PTK refutation of depth ≤ 4546 and size
≤ 2^(C₀·sparseExponent(L)) · (|F|+2)^C₀, and for width ≤ k also ≤ 2^(C(k)·g_k(n)) · (|F|+2)^C(k), with
sparseExponent(L) = L / log₂log₂(L+4). Caveat: the L-bound beats the trivial 2^n·poly refutation only for
sparse CNFs (L ≲ n·log log L / C₀); for dense CNFs it is weaker than trivial. The width bound 2^(C(k)·g_k(n))
is o(n) in the exponent but purely asymptotic (see §2). Uniform versions (Theorems A/B): one Turing machine outputs such a
refutation within the same time bound.
**Source:** arXiv:2612.06123; Lean development github.com/shosonoda/lean-cs, `tc0-subexp/`, audited at
public main cf28672 ("Publish 7629f2d", 4 Dec 2026), Lean 4.35.0, Mathlib v4.35.0; ~295k lines, 517 files.
Comparator challenge `comparator/Challenge.lean` (310 lines, 21 theorems) over definition modules
`TC0SubExp.Defs` + `TC0SubExp.Uniform.Defs` (~4k lines).
Prior check: authors' own Comparator run (2026-12-04) at **development commit 92cd523, not the public
commit**; Lean default kernel only; macOS with fake-landrun (no sandbox). No second kernel; no outside replay.
**Status: audit complete (2026-12-09). Verdict: CONFIRMED as formally stated by two independent kernels
(Lean `--fresh` and nanoda) at the public commit, with material size caveats (§2). Not peer review.**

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
- CNF: literals evaluate as expected (`ofLit (v,true) = var v`, `(v,false) = neg (var v)`), clause sequents
  are ⇒ (OR of literals), `Satisfiable` ranges over all assignments Fin n → Bool; `encLength` includes n. ✓
- Bounds: sparseExponent(L) ≤ L; g_k(n) = o(n) (`thm_g_little_o` in the challenge). Not trivially large. ✓
- Uniform statements: machine chosen before F (uniform); `∀ i, Finite (Γ i)` closes Mathlib FinTM2's
  looseness (same fix as OpenAI's UGC statement); time = TM2 steps; input encodes n in unary. ✓
- `thm_main : MainTheorem` is `∀ A : ArithPackage, MainTheoremFor A` with A unused — vacuous if ArithPackage
  is empty; do not cite it. `thm_main_explicit` / `thm_main_strong_depth` have no such hypothesis. 
- Not machine-checked: the authors' remark that PTK's rule variants (multi-formula struct, thrL/thrR forms)
  are polynomially equivalent to textbook TC⁰-Frege; plausible, unformalized.
- **Adversarial review (subagent, 2026-12-09): no fatal flaw; definitions match the informal claim.**

## 2. Findings so far
- **Documentation inconsistency (minor):** `Uniform/Compile/Laws.lean` module doc says 19 laws are
  "reported holes (`sorry` …)" and that `arithPackageGen` "is not a result before they are filled", but
  the file contains no `sorry` token outside comments (every `sorry` match in TC0SubExp/ is inside a
  comment). Apparently a stale docstring; the axiom check below is authoritative.
- **Public vs checked commit:** the authors' Comparator record names development commit 92cd523, while the
  public repo exposes a published snapshot (main cf28672 = "Publish 7629f2d"). We audit the public one.
  **Closed 2026-12-10:** our own `lake --no-cache comparator --config=comparator/config.json --paranoid`
  on the public commit cf28672 (run 48462704157, Lean 4.35.0, bubblewrap sandbox) printed "Your solution
  is okay!": statement match against the authors' challenge, standard axioms, accepted by lean4lean, nanoda, con-leche (74,804 decls, --verified), con-ron (74,804) and Lean default
  (leanchecker-paranoid's line not visible in the log; see §3b, which has the details and caveats). 2 h 49 min.
  (A first attempt, run 48451385926, ran out of runner disk; a tooling problem, fixed.)
- Paper says depth 4546; the library proves 4544 for the width form (stronger; noted by the authors).
- **Size caveat (material, like the 3-SAT audit):** the reviewer computed g_k(n)/n: below 1 for all n only
  when k = 2; for k = 3 only once n + 16 > 2^(2^18); for k = 4 for no ℓ_n ≤ 80. With unknown constants
  C₀, C(k), the width bound is a purely asymptotic statement with no effect at any physically meaningful n.
  The L-bound helps only for sparse CNFs.

## 3. Machine checks — PASSED (Actions run 48408087181, 2026-12-09, ubuntu-latest, 2 cores)
- Pinned files: Challenge.lean sha256 443353dc…14d6, Solution.lean a0e9ec1b…8f61, config.json 1e16a9f0…81d5.
- Source scan: the 2 "axiom" and 1 "native_decide" regex hits are all inside comments/docstrings
  (Uniform/Cert/Rename.lean:15, Uniform/Compile/TT.lean:9, ArithImpl/CRTTest.lean:7); 17 `sorry` mentions in
  TC0SubExp/ are comments; 22 in comparator/ are the challenge's intended placeholders.
- `lake build Challenge Solution`: 9,578 jobs, 1 h 53 min, 6.3 GB.
- `collectAxioms` on all 21 Comparator theorems: only [propext, Classical.choice, Quot.sound]
  (cor_derive_unsat: [propext, Quot.sound]).
- Planted-false-theorem control on v4.35.0: `leanchecker --fresh NegImportA` exit 1 (rejected).
- `leanchecker --fresh AuditTC0` (full closure incl. Mathlib): exit 0, 42 min, 6.6 GB.
- lean4export (v4.35.0 tag) of the 21 theorems' closure: 1,080,157,431 bytes, sha256 5a7d20d7…359f.
- **nanoda @7aa17cf: "Checked 76943 declarations with no errors", exit 0, 3.5 min**; control export of the
  planted false theorem → panic "assertion failed: self.def_eq(u, v)", exit 101 (rejected).
This is the first second-kernel and first outside replay of this development that we found.

## 3b. `lake comparator --paranoid` on the public commit (run 48462704157, 2026-12-10, audit-comparator.yml)
Closes the "authors checked 92cd523, not the public commit" caveat for the statement match.
- Run ID tied to the log via `gh api repos/SeboALee/circuit-complexity-lab/actions/runs/48462704157/jobs` →
  job log. Checkout cf28672a50f0681bf9e9778ab0750311274ba1e2 (fetched by full SHA), Lean 4.35.0 (eb6cafb7), bubblewrap sandbox,
  `lake --no-cache comparator --config=comparator/config.json --paranoid` (config sha256 1e16a9f0…81d5,
  same file as §3; 21 theorems; permitted axioms propext, Quot.sound, Classical.choice).
- Result: **"Your solution is okay!"**, exit 0, 2 h 48 min wall clock. So each of the 21 solution theorems
  has the same statement as the challenge (per Comparator's documented design: it compares the exported
  declarations, not source text; we did not read Comparator's source), uses only permitted axioms, and was
  accepted by: lean4lean ("checked 74801 declarations"), nanoda, con-leche ("accepted 74804 declarations
  (--verified)"), con-ron (same), and Lean's default kernel. The log kept only the last 60 lines, so
  leanchecker-paranoid's own line is not visible; that it ran and passed is assumed from Comparator's design
  (the help text only says `--paranoid` also runs it). Five kernels are visible in the log as accepting.
  The 74801 vs 74804 declaration counts (lean4lean vs con-*) are unexplained, presumably counting conventions.
- Only the comparator step is sandboxed; the earlier `lake exe cache get` step runs project/Mathlib code
  on the runner unsandboxed (job token is read-only). Low risk, recorded.
- `/usr/bin/time` shows ~0% CPU for the 2 h 48 min: the checking ran in sandboxed child processes it did
  not account; do not read that figure as work done.
- Earlier attempt (run 48451385926) failed from disk exhaustion (ENOSPC), not a finding; the workflow now
  frees runner disk first.
- **No negative control in this run** (configs_fail empty; the project ships no wrong-statement config).
  Adversarial review (subagent, 2026-12-11): all numbers match the log; no fatal issue; the four
  should-fix items (assumed checker, design-based claims, sandbox scope, run-ID provenance) are folded in above.
- Comparator's rejection of wrong statements and `sorry` was shown in our Cruz run 48450790948 (Lean
  v4.36.0-rc2), not on v4.35.0. Low risk, recorded.

## 3c. nanoda coverage rerun (run 52231378403, 2026-12-28 UTC, audit-generic.yml)
Purpose: show that nanoda's "Checked 76943 declarations" actually covers the audited theorems and would reject
a wrong proof of the headline `thm_main_strong_depth` (same method as the ED/UGC/Goel/VP≠VNP reruns).
Log: results/tc0-cov-52231378403.log (job 161519785407; conclusion success per `gh api` job metadata; 05:25–06:57 UTC, 1 h 32 min).
- Inputs: shosonoda/lean-cs at cf28672a50f0681bf9e9778ab0750311274ba1e2 (checked out by full SHA), subdir
  tc0-subexp, Lean 4.35.0 (eb6cafb7), `lake build Challenge Solution`, the same 21 theorems as §3 with
  thm_main_strong_depth listed first. nanoda 7aa17cf, lean4export 5a9a355 (requested tag v4.35.0; §3 records only the tag).
  Workflow at lab commit d11394b. No build cache was restored (cache miss); Mathlib from `lake exe cache get`.
- Source scan: 17 `sorry` mentions in TC0SubExp/, 22 in comparator/ (= §3); this workflow's regex (lines starting with
  `axiom`) lists 12 lines, all docstring/comment text on reading, vs 2 hits with §3's different regex; 1 native_decide hit (comment). Build: 9,578 jobs, 38 min 44 s, 9.5 GB peak RSS.
- Axioms: all 21 theorems [propext, Classical.choice, Quot.sound], except cor_derive_unsat [propext, Quot.sound] (= §3).
- Planted-false control: `leanchecker NegImportA` exit 0 (expected), `--fresh NegImportA` exit 1 (rejected, expected).
- `leanchecker --fresh AuditGeneric` (full closure): exit 0, 31 min 19 s (second independent pass; §3 had 42 min).
- Export: 1,081,041,928 bytes, sha256 4d3b6e5d…2913, 20,125,174 lines. Differs from §3's 1,080,157,431 bytes /
  5a7d20d7…359f. The theorems were passed in a different order (per the dispatch note in NEXT.md, 2026-12-27: headline moved first;
  §3's order is not recorded here) and by a different workflow, a plausible
  cause of a different byte stream; not verified: we did not diff the two exports, so the 884,497-byte difference is
  unexplained. Not a finding by itself. The record count is
  the same: **76,943 declaration records, = nanoda's "Checked 76943 declarations with no errors"** (exit 0, 2 min 8 s), as in §3.
- RECORD coverage OK: each of the 21 names has a `thm` declaration record in the export.
- NegA (planted false theorem) export: nanoda panicked at tc.rs:1006:71 `self.def_eq(u, v)`, exit 101 (rejected).
- Pairwise `mut` control not run (optional): first donor is later in the export, swapped pair has different
  universe parameters, so the tool refused both (by design).
- **Headline mutation:** auto donor TC0SubExp.mainTheorem_width_depth (line 11,104,690, earlier, different type id
  10725613 vs target type 10725745); target thm_main_strong_depth at line 11,105,185 of 20,125,174; one line changed.
  prefix_check: 126,419 constant references before the target, 0 to the target; PREFIX_DECLS = 57,182.
  maint (unmutated prefix through the target line): "Checked 57182 declarations with no errors", = PREFIX_DECLS.
  mutt (same prefix with the mutated target): panic at tc.rs:1006:71 `self.def_eq(u, v)` with
  `nanoda_lib::util::ExportFile::check_declar` in the backtrace, exit 101. muta (full mutated export): same panic, exit 101.
  GATE lines: `GATE prefix: OK`, `GATE diff: only line 11105185 differs`, `GATE maint: PASSED, checked 57182 = 57182`, muta and
  mutt `REJECTED at tc.rs:1006 def_eq (exit 101)`; no `GATE: FAILED` line and the job concluded success (via `gh api`), so the gate passed (inferred).
- Reading: since maint and mutt differ only in the target line, and no earlier record refers to the target, the
  mutt rejection comes from checking thm_main_strong_depth's value against its type. So nanoda type-checks the
  headline record itself (and would reject this wrong proof term). This rests on the export being correct (shared
  elaborator and lean4export with the Lean kernel run: "two kernels, shared inputs"); it is one mutant, not a proof
  that nanoda rejects every wrong term; the other 20 theorems got no mutation control here.
- Verdict unchanged: **confirmed as formally stated** (Lean --fresh twice, nanoda with record-level and headline
  mutation coverage), with the size caveats of §2. The mathematics is a candidate for expert review, not peer reviewed.

## 4. Significance
Proof complexity: bounded-depth threshold Frege refutations of every unsatisfiable CNF of size
2^O(L / log log L). Upper bound (proofs exist), not a lower bound; does not separate anything.
Super-polynomial lower bounds for TC⁰-Frege remain open; this result does not bear on NP vs coNP or P vs NP.
Novelty versus prior proof-complexity literature: not checked (known constant-depth Frege lower bounds are
of the form 2^(n^ε), so no conflict as far as the reviewer knows).
