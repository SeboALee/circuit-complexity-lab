# Audit: OpenAI, "VP and VNP are different" (23 Nov 2026)

Status (2026-12-26): **confirmed as formally stated by two kernels with shared inputs.** Lean kernel replay passed
(`--fresh`, control-validated, run 51735554278) with a term-level statement match against a verbatim copy of the challenge;
nanoda passed and its headline mutation controls (muta/mutt/maint + prefix check) all passed their gates (run 51903026105).
See Verdict for scope and caveats.

## Why this one
letsdatascience.com's tracker (statuses checked 3 Dec 2026) lists OpenAI's VP ≠ VNP as
"Formalized by the authors" with **no independent check listed**. VP vs VNP is the algebraic analogue
of P vs NP (Valiant 1979), so it is the closest of the November claims to our project.

## Source
- github.com/openai/math @ 231fff3d84657fd4e36282e32c099d048bbe6b68 (main, 4 Dec 2026), `lean/`,
  Lean v4.34.1 (no `lake comparator`; OpenAI ships a standalone-Comparator config
  `ComparatorChallenges/VPVNP.json` with `enable_nanoda: false`).
- Paper: `preprints/VP-and-VNP-are-different-November-23-2026/`.
- Solution: `OAI.Computability.VPVNP.Standalone.vp_ne_vnp` in `OAI/Computability/VPVNP/ClassSeparation.lean`;
  the VPVNP directory has 3,137 files.

## Step 1: exact statement (challenge `ComparatorChallenges/VPVNP.lean`, imports Mathlib only)
For every field F (any universe), with variables `Fin n × Bool` (2n variables at index n):
`(IsVP : Family F (fun n => Fin n × Bool) → Prop) ≠ IsVNP`.
- `Computes s p`: a straight-line program of s gates, each `a + b`, `a - b` or `a * b` of earlier gates,
  variables or field constants, whose output (a gate, variable or constant) **equals p as a polynomial**
  (`MvPolynomial`), not merely as a function. Constants from F are free.
- `PFamily p`: number of variables and total degree of p n are polynomially bounded (for n ≥ N).
- `IsVP p`: PFamily p and polynomial-size circuits for every n.
- `IsVNP p`: PFamily p and p n = Σ over Boolean y of g n(x, y) for a VP family g with polynomially many
  witness variables.

## Step 2: reading of the definitions
- These are the textbook definitions (Valiant 1979; Bürgisser, "Completeness and Reduction in
  Algebraic Complexity Theory", 2000): exact polynomial identity, field constants free, polynomial degree
  and arity bounds, VNP as exponential Boolean sums of VP. No intermediate-degree restriction on gates,
  which matches the usual definition (it can be removed by homogenisation).
- Form of the claim: inequality of the two predicates. With these definitions VP ⊆ VNP holds (take no
  witness variables), so "≠" means some VNP family is not in VP. We have not machine-checked VP ⊆ VNP
  for these definitions; the "≠" statement as written is what is proved.
- "Over every field" includes finite fields; over finite fields the identity-vs-function distinction
  matters and the statement uses identity (correct for VP/VNP).
- Fixed variable type `Fin n × Bool`: a family indexed this way; any standard VNP-complete family
  (e.g. permanent) can be padded into it, so this does not weaken the claim in an important way.
- Not yet checked: that `OAI.Computability.VPVNP.Valiant.Project` (the solution's own copy of the
  definitions) matches the challenge. Our replay checks this at the term level: the challenge text,
  copied verbatim into namespace `AuditCopy`, must accept OpenAI's proof term by `exact` (definitional
  unfolding). A mismatch would fail to elaborate.

## Adversarial review (subagent, 2026-12-11; source reading only)
No critical or high findings.
- `Computes`: gate i may only use `available i.val` (strictly earlier gates, line 17), so no self- or
  forward reference; s counts +, −, × gates; constants are arbitrary field elements (standard).
- `IsVNP` requires `IsVP g`, which includes PFamily g (verifier degree and arity bounded). The
  substitution keeps x formal and puts 0/1 in witness variables, summing over all 2^|W| assignments.
  `Fintype` is a subsingleton, so the existential instance cannot shrink the card.
- VP ⊆ VNP holds informally for these definitions (W = Empty, g = rename Sum.inl), so "≠" is equivalent
  to "some VNP family is not in VP"; fixing variables to `Fin n × Bool` loses nothing (embed perm_{⌊√(n/2)⌋}).
- The solution's `Valiant/ProjectModel.lean` lines 16-48 match the challenge character for character
  (one extra unused variable binder). No axiom/sorry/native_decide/extern/custom syntax in VPVNP/.
- Compared with Anthropic's Statement.lean: only polynomial-factor differences (subtraction, counting
  inputs as gates); neither is weaker in substance.
- Low: VP ⊆ VNP not formalized here; the paper's border-complexity lower bound (Thm 1.1,
  exp(Ω((log n)^{5/4}))) is **not** covered by the Lean statement, which is exact circuits only.

## Step 3b: VP ⊆ VNP machine-checked for the challenge definitions (2026-12-11)
`audit-lean/VPsubVNP.lean` copies the challenge definitions verbatim (namespace `AuditVPVNP`) and proves
`vp_le_vnp : IsVP p → IsVNP p` and `ne_iff_exists : (IsVP ≠ IsVNP) ↔ ∃ p, IsVNP p ∧ ¬ IsVP p`, for any
field, any σ and any Fintype instances (so it covers σ = fun n => Fin n × Bool).
- Actions run 48721421034 (`vpvnp-sanity.yml`, Lean v4.34.1 + openai/math's Mathlib pin at 231fff3d):
  "DEFS VERBATIM: yes" (CI diff of the definitions block against the pinned challenge file);
  both lemmas elaborate, axioms [propext, Classical.choice, Quot.sound], no sorry; negative control
  (`2 + 2 = 5`) rejected. First attempt 48719997103 died of runner ENOSPC in `cache get` (tooling).
- Consequence: the challenge's `≠` is exactly "some VNP family over Fin n × Bool is not in VP".
- Adversarial subagent (did not write the file): copy byte-identical (36 lines); statements correct and
  apply to the challenge's instance; no definitional route to a trivial `≠` found (identity of formal
  polynomials, eventual bounds, 0/1 substitution, verifier degree bounded). Its suggestions taken:
  fail CI on sorry. Not taken (Low): stating the lemmas about OpenAI's constants directly instead of a copy.
- Residual: the lemmas are about a textual copy, linked to OpenAI's constants by the CI diff, not by a
  term-level identity. The pending replay's term-level match covers the copy-vs-solution link.

## Step 4: replay (done: attempts 5 and 6 below)
Run 48714942440 dispatched 2026-12-11 04:40 UTC; at 05:43 UTC still in "Dependencies and build" (63 min).
`audit-generic.yml` with the new `extra_b64` input (the renamed-copy statement match), plus axioms,
planted-false controls, `leanchecker --fresh`, lean4export + nanoda with control.

## Replay attempts (2026-12-11), all tooling failures, no finding
1. Run 48714942440: runner killed (exit 143) after ~76 min; annotation: no space left on device.
2. Runs 48725612479, 48726980520: swap file attempts filled the disk again; runner died.
3. Run 48729287901: after aggressive disk cleanup, killed (143) at ~175 min with ~8 GB RAM in use and no
   swap (likely out of memory).
4. Run 48754776213 (16 GB swap, resumable cache): the build **ran to an error**: 26 "bad import" errors
   cascading from `error: no such file or directory`. Cause: openai/math applies compatibility patches to
   ~28 pinned dependencies in a `post_update` hook, so its README says to run `lake update` first; our
   workflow ran only `lake build`, i.e. unpatched dependencies. Our setup error, not OpenAI's.
- Fix prepared: `pre_build: lake update` input (prints any lake-manifest.json drift). Not yet re-run:
  GitHub Actions stopped starting jobs (account billing/spending limit). Needs Sebo to decide.

## Replay attempt 5 (2026-12-24 ~21:56 Pacific): run 51735554278
- The "blocked on billing" status was stale: the repo is public (API, checked 2026-12-15 and 2026-12-24), so standard
  runners are not billed, and every run since 2026-12-15 started normally. Dispatched once at Sebo's request ("run smth again").
- Inputs as attempt 4 plus `pre_build: lake update` (all 35 `require`s in lakefile.lean are pinned to 40-char SHAs, so
  update should not move revisions; the workflow prints the manifest diff), lean4export_ref 076e8e5, and the
  current workflow's record coverage + headline mutation + maint/mutt + GATE. extra_b64 = results/vpvnp-extra-2026-12-24.lean
  (= audit-lean/vpvnp_statement_copy.lean with its `/-!` header replaced by a `--` line, since it is appended mid-module).
- Expected ~3–4 h; build step capped at 280 min; progress cached, so a time-out is resumed by re-dispatching the same inputs.

### Attempt 5 result (read 2026-12-25 ~21:30 Pacific). Log: `results/vpvnp-replay-51735554278.log`
Job ran 5 h 55 min and was **cancelled by the job time limit (355 min) during the headline mutation control**;
everything before that finished:
- Checked out 231fff3d84657fd4e36282e32c099d048bbe6b68; toolchain v4.34.1; source scan: 566 `sorry` words in
  ComparatorChallenges (challenge stubs), 7 in OAI (comments or other projects; the axioms check below is what counts);
  6 lines starting with "axiom" are all doc-comment prose; no native_decide/implemented_by/extern.
- `lake update`: "lake-manifest.json changes after pre_build: (no changes)" → pinned revisions built.
- Build (resumed from attempt 4's cache): "Build completed successfully (12173 jobs)", 2 h 38 min, 14.9 GB max RSS.
- `AXIOMS OAI.Computability.VPVNP.Standalone.vp_ne_vnp: [propext, Classical.choice, Quot.sound]`; non-standard: none.
  Statement: `∀ (F : Type u_1) [inst : Field F], Valiant.Project.IsVP ≠ Valiant.Project.IsVNP`.
- **Term-level statement match:** `EXTRA STATEMENT CHECK ELABORATED`. The extra (results/vpvnp-extra-2026-12-24.lean)
  copies the challenge definitions verbatim into namespace `AuditCopy` and proves the copied statement by
  `exact OAI.Computability.VPVNP.Standalone.vp_ne_vnp F`; the audit module compiled (a failure exits the step), so
  OpenAI's proof term has the copied statement's type up to definitional unfolding (addDecl kernel-checks it, and
  `leanchecker --fresh AuditGeneric` replays it). This narrows the "solution copy vs challenge" gap of Step 2 and the
  copy-vs-constants residual of Step 3b. Residual (reviewer Medium): the copy was elaborated in the solution's
  environment (Mathlib + ClassSeparation, `open scoped Classical`), so instance choices (e.g. `Fintype`, `DecidableEq`)
  could differ from the challenge's own Mathlib-only elaboration; not checked by nanoda (export = target closure only).
- Planted-false control: plain leanchecker exit 0, `--fresh` exit 1 (expected). `leanchecker --fresh AuditGeneric`:
  exit 0, 2 h 35 min, 14.8 GB (full closure incl. AuditCopy.copy_matches_solution).
- lean4export 076e8e5 (pin used); export 1,806,396,163 bytes, SHA-256 81ece3a7…c1e6ff, 33,066,872 lines;
  RECORD coverage OK (`thm`); 134,244 declaration records = nanoda "Checked 134244 declarations with no errors" (exit 0,
  2 min 35 s). NegA rejected (tc.rs:1006:71 def_eq, exit 101).
- prefix_check: target is the last line (33,066,872), one `thm` record, 0 earlier refs, PREFIX_DECLS 134,244.
- Headline mutation `muta`: auto donor `OAI.Computability.VPVNP.vp_ne_vnp` (the main-definitions theorem that
  Standalone.vp_ne_vnp is proved from, via `isVP_iff`). prefix_check took 11:26→11:45; `### nanoda muta` started
  11:48:19 and the job was cancelled at 11:51:45, i.e. **~3.4 min into muta** (its own cap is 30 min). nanoda main needed
  2 min 35 s with 2 threads and muta runs with 1, so muta had probably not yet reached the target (last line).
  maint/mutt never ran; no GATE lines. **Not a finding**: the cause is the 355-min job limit (reviewer correction; an
  earlier draft wrongly said ~23 min and blamed the donor). Precaution anyway: a restatement donor could be defeq to the
  target, making muta ACCEPTED and useless as a control, so mutate_export.py `auto` now skips donors with the target's
  final name component; audit-generic.yml gains `skip_fresh` (= id of an earlier run with the same inputs that passed
  `--fresh`) so a controls-only rerun fits in 6 h.

### Attempt 6 (2026-12-25 ~21:28 Pacific): run 51903026105, controls only
Same inputs as attempt 5 plus `skip_fresh: 51735554278` (that run's `--fresh` passed with these inputs). First use of
the 11-input workflow: dispatch accepted.

### Attempt 6 result (read 2026-12-26 ~21:30 Pacific). Log: `results/vpvnp-controls-51903026105.log`
Job `audit` conclusion success, 05:28:33 → 06:46:03 UTC (1 h 18 min) per `gh api …/runs/51903026105/jobs` metadata; nanoda 7aa17cf.
- Build restored from cache key `audit-openai-vp-vnp-231fff3…-51735554278`; `lake exe cache get` + build completed.
- `AXIOMS OAI.Computability.VPVNP.Standalone.vp_ne_vnp: [propext, Classical.choice, Quot.sound]`; non-standard: none.
  Statement copy elaborated (`EXTRA STATEMENT CHECK ELABORATED`). Planted-false control: plain exit 0, `--fresh` exit 1.
- `### leanchecker --fresh AuditGeneric SKIPPED: passed in earlier run 51735554278` (by design; that run's log shows exit 0).
- Export: SHA-256 81ece3a7…c1e6ff, 1,806,396,163 bytes, 33,066,872 lines — byte-identical to attempt 5. RECORD coverage OK
  (`thm`), 134,244 declaration records.
- `MUTATE auto skip: OAI.Computability.VPVNP.vp_ne_vnp (same final name component as the target)`; donor
  `OAI.Computability.VPVNP.separation_lower_bound` (line 33,058,469). Target line 33,066,872 (last line), value
  32029548 → 32021385; types 32029469 (target) vs 491721 (donor), i.e. different type expressions. 1 line changed.
- prefix_check: 274,899 const refs scanned before the target, 0 refer to it, PREFIX_DECLS 134,244, OK.
- nanoda main: "Checked 134244 declarations with no errors", exit 0 (3 min 03 s). NegA: tc.rs:1006:71 def_eq, exit 101.
- muta: panicked at src/tc.rs:1006:71 `assertion failed: self.def_eq(u, v)`, exit 101 after 5 min 44 s; the only
  `nanoda_lib::` backtrace frame captured by the workflow's grep is `ExportFile::check_declar` (no infer frame shown).
- maint (= unmutated file, since the target is the last line, so it repeats main and is not a separate control): "Checked 134244 declarations with no errors", exit 0.
- mutt (= muta, same reason): same panic site, exit 101.
- GATE: prefix OK; diff only line 33066872; maint 134,244 = 134,244; muta and mutt REJECTED at tc.rs:1006 def_eq; no
  `GATE: FAILED` line; job conclusion success. (GATE prints coverage/main/neg lines only on failure.)
- Reading: nanoda's pass type-checked this record's value against its declared type (a one-line value swap at the last
  line is rejected at the value-vs-type def_eq check, while the identical file without the swap passes). Same tooling and
  reading as for UGC/ED/OSF/AA; it rests on our reading of tc.rs:1006 and on prefix_check.py / mutate_export.py.

## Verdict (2026-12-26, after attempt 6)
**Confirmed as formally stated, by two kernels with shared inputs (Lean kernel + nanoda).** (Audit verdict on the Lean
artifact only; the mathematical claim remains a candidate for expert review.)
`OAI.Computability.VPVNP.Standalone.vp_ne_vnp` at openai/math 231fff3 is accepted by Lean's kernel (fresh full replay,
run 51735554278: the `--fresh` step printed exit 0; that job was later cancelled at the time limit during nanoda muta,
and predates the fail-on-non-zero-`--fresh` fix, harmless since the exit was 0; planted-false control behaves), with only the three standard axioms, and its type matches a verbatim copy
of the challenge statement by `exact` (definitional, kernel-checked; elaboration-environment residual above). nanoda
accepts the record-covered export (134,244 declarations) and rejects the one-line headline mutation of this theorem's
proof term at its value-vs-type check, while the unmutated file passes (run 51903026105). With Step 3b, the statement means:
some family over `Fin n × Bool` is in VNP and not in VP, over every field, for exact (not border) algebraic circuits.
**Caveats:** (1) Both kernels read data produced by Lean's elaborator, and nanoda's from lean4export (shared inputs; not
independent elaboration). (2) The statement copy was elaborated in the solution's environment (instance residual, attempt 5
notes). (3) The paper's border-complexity bound (Thm 1.1) is not covered by the Lean statement. (4) Our reading of
the challenge definitions had one adversarial review (2026-12-11); a definitions mismatch would not be caught by any kernel.
(5) The mutation control's attribution rests on our reading of nanoda's tc.rs:1006 and on our own scripts.
**Significance:** if correct, a major result in algebraic complexity (Valiant's conjecture). It is **not P ≠ NP**:
VP ≠ VNP is the algebraic analogue (Valiant 1979), and this audit uses or claims no implication between the two.
