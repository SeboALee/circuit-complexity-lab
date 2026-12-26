# Audit: OpenAI's Lean formalization of the Unique Games theorem (family 102)

**Claim:** for every fixed 0 < ε, δ < 1/2 there is a deterministic polynomial-time reduction from
(binary-encoded) 3SAT to unique games — fixed alphabet F₂^s, every constraint a translation,
nonempty unweighted simple bipartite instances — with value ≥ 1 − ε on satisfiable inputs and ≤ δ
on unsatisfiable ones. This is (a strong form of) Khot's Unique Games Conjecture as NP-hardness.
**Sources:** OpenAI, "The Unique Games Theorem" (preprint, 23 Sep 2026, released 6 Oct 2026);
Lean scope note `lean/docs/102.md`; challenge statement `lean/ComparatorChallenges/UniqueGamesTheorem.lean`
(239 lines; Comparator config `UniqueGamesTheorem.json`, permitted axioms propext / Quot.sound /
Classical.choice, **"enable_nanoda": false**); solution module `OAI.Computability.UniqueGames.Main`
(478 files under `lean/OAI/Computability/UniqueGames/`), theorem `OAI.UniqueGamesTheorem.theorem11`.
Audited at openai/math commit 231fff3 (4 Dec 2026), Lean 4.34.1, Mathlib d13f23b7.
**Status (2026-12-09 UTC): CONFIRMED as formally stated, by two independent kernels (see §2, §3). Not peer review;
the mathematics and the statement's adequacy remain for experts.**

## 0. Prior independent checks found
- Ariel Elboim (github.com/lgboim/unique-games-short-proof, `lean_check/`), 9 Oct 2026, commit fd4aeeb:
  official Comparator run → "Your solution is okay!" (statement match + Lean-kernel replay);
  `#print axioms theorem11` → propext, Classical.choice, Quot.sound. Caveats in his own log:
  landrun sandbox "runs-but-not-enforcing" (the sandbox guards against malicious build code, not
  logic); Lean kernel only (nanoda disabled by the config). Older commit than ours.
- Tracker (kingy.ai, read 7 Dec): no independent replay listed for this entry.
- Human expert status (searched 7 Dec): Dana Moshkovitz, "On The Proof of The Unique Games Conjecture",
  ECCC TR26-353 (29 Nov 2026), states the conjecture was proved by OpenAI and explains the proof
  (outer PCP / inner code framework, new code); she disclosed AI-assisted reading. A Zenodo "AI and
  Mathematics Research: Monthly Report, October 2026" says specialists confirmed the UGC result.
  So mathematical acceptance is well under way; what is missing is an independent second-kernel check.

## 1. Statement faithfulness (DONE, by reading the challenge file and Mathlib)
- Unique game: `Instance q` = vertex count + nonempty list of constraints; each constraint has a
  source, target and a `PermutationTable` (forward and inverse tables with both inverse laws → a
  genuine bijection of the alphabet). Satisfied iff π(label(source)) = label(target). ✓
- Value: (number satisfied)/(number of constraints), as a real; multiplicities kept; `SimpleBipartite`
  additionally forbids parallel edges and fixes a bipartition. Unweighted. ✓
- Source problem: 3SAT with sparse variable names, encoded in binary; `decodeFormula` uses a canonical,
  prefix-free framing and rejects non-canonical names and trailing bits; `language` = decodes to a
  satisfiable formula. Malformed inputs are NO instances (soundness must hold for them too — fine). ✓
- Reduction object: alphabet q ≥ 2 and an identification Fin q ≃ F₂^s fixed BEFORE the input
  quantifier (so alphabet depends only on ε, δ); `construct : List Bool → Instance q`; every output is
  a translation instance (π(x) = x + shift in F₂^s). ✓
- Polynomial time: `Turing.TM2ComputableInPolyTime id gameBits construct` (Mathlib, Computability/
  TuringMachine/Computable.lean at d13f23b7): a bundled multi-stack Turing machine (`FinTM2`, finitely
  many stacks, labels and states; finite input alphabet), with a polynomial p such that on input x the
  machine halts within p(|x|) steps with output exactly gameBits(construct x). Mathlib's FinTM2 only
  requires the INPUT stack alphabet to be finite; the statement adds `FiniteAlphabet` (every stack
  alphabet finite), closing that looseness. Program statements are finite over finite state (each step
  runs one finite statement tree: O(1) work); the machine is a single structure field fixed before the
  input quantifier (uniform). Halting via `haltList` additionally requires all other stacks empty and the
  state reset — stricter, costs at most polynomial overhead. ✓
- Output encoding `gameBits`: unary words for vertices, q, #constraints, then per constraint source,
  target and the q table entries — uniquely decodable given these lengths, so the machine's output
  determines the instance. Unary encoding only makes the polynomial-time requirement stricter. ✓
- Completeness/soundness: ∀ input in language → ∃ labeling with value ≥ 1 − ε; ∀ input not in language
  → ∀ labelings value ≤ δ. ✓ Quantifiers: theorem11 : ∀ ε δ in (0, 1/2), Nonempty (BinaryGapReduction ε δ). ✓
- Reading: a Karp reduction from an NP-complete language with these gaps = NP-hardness of
  (1 − ε, δ)-Gap-UG on fixed alphabet = the UGC (in a strong form: affine/translation constraints over
  F₂^s, simple bipartite, unweighted). Restricting ε, δ < 1/2 loses nothing (small ε, δ are the content).
- Non-vacuity: since ε, δ < 1/2, δ < 1 − ε, so completeness and soundness exclude each other; the
  language has YES inputs (`[false]` = empty formula) and NO inputs (`[true]` fails to decode), so
  `construct` must genuinely separate them. Division by zero excluded by `nonempty`.
- Caveat: `Nonempty` + Classical.choice permits a non-constructive existence proof; the machine exists
  and is finite, but "explicit" (namespace name) should not be read as "constructed" unless the
  solution's term is inspected.
**Adversarial review (subagent, 2026-12-07): no fatal or significant issue; the two points above
(haltList strictness, non-constructive existence) added.** Pending: check that the solution's definitions
equal the challenge's (Comparator did this for Elboim at fd4aeeb; our job prints them at 231fff3).

## 2. Machine checks — Actions run 47977117184 (2026-12-08 03:13–06:27 UTC), all steps success
Key lines: `results/ugc_run_47977117184_key_lines.txt`; full console log: `results/ugc_run_47977117184_full.log`.
- Pinned source: openai/math 231fff3d…; challenge file SHA-256 c82b5f04…33a0, config bff621de…8050
  (re-fetched in this session: identical).
- Source scan of the 478-file UniqueGames tree: 0 `sorry`, 0 `axiom` declarations, 0
  `native_decide` / `implemented_by` / `@[extern]`.
- Build `OAI.Computability.UniqueGames.Main`: success, 9401 jobs, 2 h 18 min, 6.5 GB peak RSS.
- Our own `collectAxioms`: theorem11 depends on **[propext, Classical.choice, Quot.sound]** only.
  `#check` statement matches §1.
- **Lean kernel, `leanchecker --fresh AuditUGC`** (full transitive closure incl. Mathlib and Lean core):
  exit 0, 37 min 20 s, 6.7 GB. Control: `--fresh` on a module importing a planted false theorem
  (`NegA.bad : False := True.intro`, added with the kernel skipped) → exit 1, "expected to have type False".
- **Second kernel, nanoda_lib @7aa17cf (v0.4.33, Rust)** on lean4export @076e8e5's export of theorem11's
  closure (682,344,979 bytes, SHA-256 324a6b4b…6e92), permitted axioms [propext, Classical.choice,
  Quot.sound], unpermitted axioms a hard error: **"Checked 71042 declarations with no errors"**, exit 0,
  57 s (≈1,250 decls/s, in line with the element-distinctness run's ≈1,090/s). nanoda's own pretty-print of
  theorem11 matches §1 up to binder names: it shows `_hεhalf`/`_hδhalf`, the names used by
  `exists_binaryGapReduction` — most likely lean4export sharing one copy of two types that differ only in
  binder names (harmless; binder names are irrelevant to the kernel). Control: export of `NegA.bad` → exit 101,
  "assertion failed: self.def_eq(u, v)" (same rejection as in the element-distinctness control; the
  message does not name the declaration, but the control export contains only NegA.bad and its
  dependencies False / True / True.intro). The control is narrow: it shows nanoda rejects a planted false
  theorem, not that it checks bodies deep inside a large export; the 71,042 count is not cross-checked
  against an outside source (unlike element distinctness, where Robin's count matched).
- **Definitions vs challenge (done 2026-12-09 by source diff, at 231fff3):** the solution re-declares the
  statement in `OAI/Computability/UniqueGames/Model.lean`. `diff` against the challenge file: lines 1–225
  (every definition, same `import Mathlib` only) are **byte-identical**; the only difference is that
  Model.lean omits the `theorem11 … := by sorry` block. theorem11 itself (`Theorem.lean`) has
  character-identical statement text and is proved by `exists_binaryGapReduction`. Because theorem11 is
  elaborated with more imports than the challenge, we grepped the tree for global instances or
  notation on ℝ (`LT`, `LE`, `Div`, `HDiv`, `OfNat`, …): none (one `local notation` unrelated).
  The job's `#print` of 29 of the challenge's 32 non-theorem constants (plus Mathlib's
  `TM2ComputableInPolyTime`, `FinTM2`) from the solution environment succeeded (exit 0); not printed:
  `Integration.BinaryLinear.F2`, `.Vector` (covered by the diff; the printed `IsTranslationInstance` and
  `BinaryGapReduction` refer to `OAI.UniqueGamesTheorem.Integration.BinaryLinear.Vector` by full name, and
  Lean forbids duplicate full names). theorem11's constants are the Model.lean ones (no `open` in
  Theorem.lean; `#check` and nanoda agree). **Not term-compared:** the hidden instance arguments (LT,
  OfNat, HDiv on ℝ) in theorem11's type; the grep cannot rule out a generic instance among ~340
  instance-like lines. Residual risk judged very small.
  This is the check Comparator does mechanically; we did it by diff + grep, which is weaker than a
  term-level comparison (a term-level `Expr` equality check is a possible follow-up, low priority).

## 3. Verdict (2026-12-09 UTC)
Adversarial review (separate subagent, 2026-12-09): no fatal issue; fixed a wrong count of printed names,
softened "identical" (instances not term-compared), added the binder-name note, narrowed the control and
"first" claims.
**Confirmed as formally stated**, i.e. `OAI.UniqueGamesTheorem.theorem11` at openai/math 231fff3 is
accepted by Lean's kernel (fresh full replay, control-validated) and by nanoda (independent Rust kernel,
control-validated), with only the three standard axioms, and its statement uses definitions byte-identical by source diff to
the published 239-line challenge (statement instances not term-compared — §2), which §1 reads as NP-hardness of (1 − ε, δ)-Gap-UG on alphabet F₂^s.
This is the first public second-kernel (non-Lean) check of this result that we found (OpenAI may have
run one internally): the challenge config
had nanoda disabled and Elboim's Comparator run (at an older commit, fd4aeeb) used Lean's kernel only.
**Remaining trust:** Lean elaborator + lean4export produced the data both kernels saw (shared);
Mathlib's `TM2ComputableInPolyTime` definitions (read in §1, not independently re-derived); our reading of
the statement (one adversarial review); `Nonempty` allows a non-constructive proof. Formal verification
says nothing about whether the 239-line statement is the "right" formalization beyond our reading.
**Not P ≠ NP** (see §4).

## 4. Significance (for any summary)
If correct, this is a major result in hardness of approximation (UGC open since 2002). It is NOT P ≠ NP:
it shows Gap-UG is NP-hard, i.e. approximating UG is as hard as NP, with no bearing on whether P = NP.
Formal verification addresses correctness relative to the statement; acceptance still needs expert
review of the 239-line statement and of the mathematics.

## 2b. Coverage rerun + statement-constant provenance (dispatched 2026-12-24 ~21:26 Pacific; RESULT below)
- audit-generic.yml run **51731802351** (one job, ~3.5 h expected; public repo, not billed). Inputs: openai/math
  231fff3d…, subdir `lean`, target `OAI.Computability.UniqueGames.Main`, theorem `OAI.UniqueGamesTheorem.theorem11`,
  lean4export_ref 076e8e5… (no v4.34.1 tag exists; check the "lean4export <sha> (requested …)" line, since a failed
  fetch silently falls back to master), pre_build empty, as in the first UGC run, which built fine. Correction (same evening): the pre-dispatch reviewer said 231fff3's lakefile has no post_update hook; it does (lakefile.lean ~l.322, plus a run_cmd that patches before resolution). It patches iut, tate-curves-theta, genl, heights, pi1, … (preResolutionPatchNames), which the UGC tree did not need in the first run.
  Adds record-level coverage, headline mutation (`muta`, auto donor), `maint`/`mutt` + prefix_check + GATE.
- extra_b64 = `results/ugc-cov-extra.lean`: prints `STMTCONST <const> <module>` for every constant in theorem11's
  TYPE, plus `pp.all` of the statement. Purpose: the §2 caveat "instances not term-compared". It shows whether any
  constant in the elaborated statement is DECLARED in a solution-only module. It is NOT a term-level equality with
  the challenge's elaboration (that needs a module importing only Model + `Expr.eqv`; not attempted).
  Read STMTCONST from the full job log (the "statements" section is cut at 400 lines).
- Offline source grep at 231fff3 (2026-12-24, 478 files of lean/OAI/Computability/UniqueGames, sparse clone),
  for global attribute/priority changes that could make elaboration pick a *different Mathlib* instance (reviewer
  Medium): no `attribute [-…]`; no non-local `instance (priority := …)` (one `local instance` at priority 2000 in
  Inverse/KMSAnalyticHybridEnergyImageTransportLemmas.lean); no top-level `set_option` lines (grep `^\s*set_option`
  without ` in`); no `scoped instance`/notation; no instance declarations mentioning ℝ. Four global
  `attribute [instance]` lines make solution-declared defs instances (Gadgets/ActualGadgetLemmas.lean:35–36,
  Gadgets/QuotientLemmas.lean:369, Reduction/ActualSourceLemmas.lean:82); if theorem11's statement used any of
  them, STMTCONST would report a solution module. Grep limits: macros or elaborators could hide such commands.
- Pre-dispatch reviewer (separate subagent): confirmed `findModuleOf?`, `Expr.getUsedConstants`,
  `ToString (Option α)` exist in v4.34.1 core source; no blocking issue. Gaps recorded: (Medium) Mathlib-instance
  selection, covered only by the grep above; (Low–Medium) a module name starting `Mathlib.` from a third-party
  package would look like Mathlib → next session, check every reported module exists in mathlib4 at d13f23b.

### 2b result (read 2026-12-25 ~21:30 Pacific): run 51731802351, job passed (1 h 18 min)
Log: `results/ugc-cov-51731802351.log`.
- lean4export line: `lean4export 076e8e57707e813375e8f9da8bf989799ace9680 (requested 076e8e5…)` — the pin was used.
- AXIOMS theorem11: [propext, Classical.choice, Quot.sound]; non-standard: none. `EXTRA STATEMENT CHECK ELABORATED`.
- Planted-false control: plain leanchecker exit 0, `--fresh` exit 1 (as expected); `leanchecker --fresh AuditGeneric`
  exit 0 (35 min, 12.6 GB).
- Export SHA-256 324a6b4bfa1f…3c12f86e92 = the first run's (byte-identical); 12,733,201 lines; RECORD coverage OK
  (theorem11: `thm`), 71,042 declaration records = nanoda "Checked 71042 declarations with no errors" (exit 0).
  NegA rejected (tc.rs:1006:71 def_eq, exit 101).
- Headline mutation: auto donor `OAI.UniqueGamesTheorem.FromMatrixGap.reduction._proof_18` (line 12,732,906).
  theorem11 is the LAST line of the export (12,733,201 of 12,733,201), so no declaration follows it and `mutt` = `muta`
  (truncation is a no-op); prefix_check: one `thm` record with that name, 173,167 const refs before it, 0 to it.
  GATE: prefix OK; diff only line 12733201; maint 71,042 = 71,042; muta and mutt REJECTED at tc.rs:1006 def_eq (exit 101).
  → nanoda really type-checks theorem11's record (on the shared lean4export data).
- STMTCONST (20 constants in theorem11's elaborated type): every module is `Init.*` (e.g. `Nat.instNeZeroSucc` in Init.Data.Nat.Basic), `Mathlib.*`, or
  `OAI.Computability.UniqueGames.Model` (only for `…MachineOutputContract.BinaryGapReduction`, the challenge-copy module).
  No constant comes from a solution-only module. `pp.all` shows the instances: `Real.instLT`, `Real.instZero`,
  `Real.instOne`, `Real.instNatCast`, `Real.instDivInvMonoid` via `DivInvMonoid.toDiv`, `instOfNatAtLeastTwo` with
  `Nat.instAtLeastTwoHAddOfNat`/`Nat.instNeZeroSucc` (the numeral 2) — the standard Mathlib elaboration of `0 < ε`, `ε < 1/2`.
- Mathlib module check (reviewer Low–Medium from 2026-12-24): blobless fetch of mathlib4 at
  d13f23b723b8a846827a245b89c10fc7d3f11612 (the rev in openai/math's lake-manifest.json at 231fff3). All four reported
  Mathlib modules exist there: `Mathlib/Basic/Real/Basic.lean` (declares `structure Real` l.36, `instance : Zero ℝ` l.90,
  `One ℝ` l.94, `instNatCast` l.161, `LT ℝ` l.266, `instDivInvMonoid` l.476; `Mathlib/Data/Real/Basic.lean` is now a
  `deprecated_module (since := "2026-08-27")` re-export of it, which explains the unfamiliar path),
  `Mathlib/Algebra/Group/DivInvMonoid.lean` (class l.142, extends Div), `Mathlib/Data/Nat/Cast/Defs.lean`
  (`instOfNatAtLeastTwo` l.43), `Mathlib/Data/Nat/Init.lean` (anonymous `instance (n) [NeZero n] : (n + 1).AtLeastTwo`,
  which we take to be `Nat.instAtLeastTwoHAddOfNat` by Lean's auto-naming; name not matched mechanically).
  Not checked: that no other of the 58 manifest packages also ships a module of the same name.
- Effect on §2's caveat "instances not term-compared": narrowed, for the 20 constants appearing directly in the type
  (STMTCONST does not traverse the body of `BinaryGapReduction`; that body is covered by §2's source diff). These hidden instances are the standard Mathlib
  ones for ℝ and come from Mathlib modules, not from the solution. Still not a term-level `Expr` equality with the
  challenge's own elaboration (not attempted).
- Verdict §3 unchanged: confirmed as formally stated, two kernels (shared lean4export input), now with record-level and
  headline-mutation coverage of nanoda on theorem11.
