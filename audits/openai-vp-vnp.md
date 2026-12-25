# Audit: OpenAI, "VP and VNP are different" (23 Nov 2026)

Status: **IN PROGRESS** (statement read done; outside replay dispatched 2026-12-11)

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

## Step 4: replay (pending)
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

## Verdict
Pending (statement read and adversarial review done; replay blocked on CI billing).
