# Audit: superlinear circuit lower bound for element distinctness

**Claim:** every B2 Boolean circuit deciding element distinctness of 2^w records of 2w bits
(n = 2w·2^w input bits) has size Ω(n (log n)^σ) for some σ > 0.
**Source:** OpenAI, "The matrix multiplication exponent is nine-fourths" (24 Nov 2026),
Thm 2.2 (Lean: `BatchDescent.manyList`, openai/math); Boolean corollary `circuit_lower` by
Rickard Robin, github.com/rille111/matmul-9-4-listdistinct (commit 0556ffa, 26 Nov 2026).
**Audit date:** 2026-12-06. openai/math checked at commit 231fff3 (4 Dec 2026).
**Status: in progress (kernel replay partial, v2 rerun pending). Not peer reviewed by anyone. No claim of correctness by us.**

## 1. What is machine-checked vs trusted (per Robin's repo, not replayed by us)
- `circuit_lower` and its full dependency closure (45,579 declarations, incl. the upstream
  proof of `BatchDescent.hard`) reported accepted by two kernels: Lean's (leanchecker, this
  module only, imports trusted) and nanoda (full closure), axioms only propext /
  Classical.choice / Quot.sound, with a negative control.
- Not checked by any human: ~93k of the ~94k upstream lines used (Robin read ~1k).
  Note: for correctness this matters less than it sounds. A kernel-checked proof is correct
  relative to its *statement*; humans need only check the statement's definitions (§2).
- Trusted: Lean/nanoda kernels; Robin's report of running them; σ is non-explicit.

## 2. Statement faithfulness — our check (DONE)
Read every definition the statement of `circuit_lower` uses: `Gate`, `run`, `WF`, `output`,
`inputBits`/`toW`/`toL`/`app`/`wl` (ListDistinct.lean); `Wire`, `Val`, `wd`, `Rewire`, `word`,
`tree`, `flatten` (Network.lean); `Rewire.inverse`, `DNet` (FunctionNetwork.lean);
`listBits = 2·w·2^w` (ListBounds.lean).
Findings:
- (a) The circuit model is a genuine B2 straight-line program: any of 16 binary ops, unbounded
  fan-out, acyclic by `WF`, size = number of gates, output = last gate.
- (b) `inputBits` is a bijection onto bit lists of length n (built from `Rewire`, which is
  proven invertible), so "the circuit computes the function" is a real, satisfiable condition.
- (c) `flatten w x` is the list of the 2^w whole records (each 2w bits); `Nodup` uses
  structural equality, so the target is exactly element distinctness of records.
- (d) No vacuity: F can be ZMod 2; `getD`/`headD` defaults unreachable or harmless.
- (e) Conclusion ⇔ 12s > n(w^σ − 9) − 3 with w = Θ(log n) ⇒ s = Ω(n (log n)^σ).
- The bound is proven for the larger `Net` model and transferred via a Lean-proved embedding
  (circuit → network with ≤ 2n + 4s vertices); a bound for a larger model implies one for circuits.
Adversarial review (separate subagent): found no flaw in (a)–(e).
**Verdict on this step: the formal statement says what is claimed.**

## 3. Our replay on GitHub Actions — run 47746781219 (2026-12-07 UTC): PARTIAL, not yet conclusive
Setup: openai/math @ 231fff3 + Robin's ListDistinct.lean @ 0556ffa (sha256 verified before copy),
Lean 4.34.1 (commit 5045d00), Mathlib oleans from the community cache, OAI modules built from source
(3352 jobs, "Build completed successfully"). Workflow: `.github/workflows/audit-element-distinctness.yml`.
Console log read via the API (artifact download blocked from our sandbox).

What it shows:
- Elaboration of ListDistinct.lean: no errors. `#print axioms` (commands inside Robin's file) for
  `circuit_lower`, `circuit_dnet`, `deterministic_lower`, `BatchDescent.hard`, `BatchDescent.manyList`:
  only propext, Classical.choice, Quot.sound. Grep of the MatrixExponent tree: 0 `sorry`, 0 `axiom`.
- The printed statement of `circuit_lower` is `n(w^σ − 3) < 3(2n + 4s + 1)`, n = listBits w = 2w·2^w,
  eventually in w, σ > 0 non-explicit — identical to what §2(e) analysed (⇔ 12s > n(w^σ − 9) − 3).
- `leanchecker ListDistinct` (module only, imports trusted): no output, 37 s.
- `leanchecker --fresh ListDistinct`: no output, logged exit status 0, ~8 min.

Why this is NOT yet an independent full-closure check (adversarial subagent review, 2026-12-06; all
findings verified by us against the log timestamps):
1. No negative control: silent exit 0 is also what an ignored flag or a no-op would print.
2. `leanchecker --help` printed nothing and ran ~16 min (04:43→04:59); behaviour of the CLI was
   never confirmed. (We first misread this as a 24-min fresh replay — wrong; fresh took ~8 min.)
   No declaration count to compare with Robin's 45,579.
3. Artifact lost all log files (written to `work/`, uploaded from repo root). Only console remains.
4. No `pipefail`: exit codes of every piped step except the fresh one were masked.
5. Axiom output came from Robin's own file; should be printed from a file we write.
6. "Independent" means re-execution by us with the same toolchain binary, upstream code and Mathlib
   cache — not a second kernel (Robin also ran nanoda; we did not).
7. 11 dependency packages (iut, belyi, pi1, …) reported "local changes"; not yet examined.
**Status of this step: partial corroboration of Robin's report.**

Fix pushed: `audit-element-distinctness-v2.yml` — pipefail, logs to `logs/` and echoed to console,
`time -v` on every checker call, axioms + constant count from our own `AuditAxioms.lean`, package
git state, and controls: `NegControl` adds a FALSE theorem with kernel checking skipped;
`NegControlImport` imports it. Expected: plain `leanchecker NegControlImport` passes, `--fresh`
FAILS. If that holds and `--fresh ListDistinct` exits 0, the full-closure replay is confirmed.

## 4. Remaining gaps (open)
1. Read v2 results (above). Optional later: second kernel (nanoda / lean4lean) — Robin did this.
2. **Plausibility / expert review.** A superlinear bound for general B2 circuits would far exceed
   the linear frontier (4n preprint). If the statement is faithful (§2) and the kernel check replays,
   a hidden problem would have to be a kernel bug — but expert review of the mathematics is still
   needed for acceptance.
3. Scope caveat for any summary: n restricted to 2w·2^w; σ non-explicit and possibly tiny.
4. Two companion manuscripts the prose proof relies on: irrelevant to the formal claim if the
   kernel check covers the closure, relevant to human understanding.

## Kernel-replay control (2026-12-07, runs 47765972819 and 47766664758)
Standalone job `leanchecker-control.yml`, on Lean v4.34.1 AND v4.35.0: module `NegA` plants
`NegA.bad : False` with kernel checking skipped (`debug.skipKernelTC`); `NegImportA` imports it;
`NegHop2` imports `NegImportA` (two hops). Results, identical on both versions:
- `leanchecker NegImportA`, `leanchecker NegHop2` (imports trusted): exit 0 — the false theorem slips through.
- `leanchecker --fresh NegImportA` and `--fresh NegHop2`: exit 1, "(kernel) declaration type mismatch, 'NegA.bad'".
- `#print axioms NegA.bad` printed "does not depend on any axioms" — axiom printing alone cannot detect this.
Conclusion: `leanchecker --fresh M` re-runs the kernel on the full transitive import closure of M;
a silent exit 0 means every declaration in that closure passed the kernel.

## Verdict (2026-12-07)
**Confirmed, as formally stated, by independent kernel replay.** Run 47755688590 (Lean 4.34.1,
openai/math @231fff3 built from source, Mathlib oleans from the community cache at the manifest's
pinned rev d13f23b7, Robin's file sha-verified): `leanchecker --fresh ListDistinct` exit 0
(12:07 wall, 4.1 GB, environment of 473,124 constants); our own `collectAxioms` on `circuit_lower`,
`deterministic_lower`, `BatchDescent.hard`, `BatchDescent.manyList`: only propext, Classical.choice,
Quot.sound (would show Lean.ofReduceBool / trustCompiler if native_decide were used). Together with
the control above and the statement-faithfulness check (§2), this independently corroborates
Robin's report.
Shared trust (not independent of Robin): same Lean kernel implementation and binary version,
same Mathlib cache, Robin's source file for the Boolean corollary. A second kernel (nanoda, which
Robin ran; or lean4lean) would remove the shared-kernel caveat.
Still needed for acceptance: human expert review of the mathematics. Scope: n = 2w·2^w only;
σ > 0 non-explicit and possibly tiny; element distinctness is in P, so no bearing on P ≠ NP.

## Second kernel: nanoda (2026-12-07, Actions run 47965756317) — PASSED
- Our own rebuild (openai/math @231fff3, Robin's file sha-verified, Lean 4.34.1, lean4export @076e8e5
  built with v4.34.1) produced an export of the same five declarations Robin exported whose
  SHA-256 **matches Robin's published export byte for byte** (e5390fa9…7d04, 462,908,674 bytes).
- nanoda_lib @7aa17cf (v0.4.33, newer than Robin's 0.4.32 @0da9f98), built from source on Linux,
  permitted axioms [propext, Classical.choice, Quot.sound], unpermitted_axiom_hard_error = true:
  **"Checked 45579 declarations with no errors"**, exit 0, 41.8 s — same declaration count as Robin.
  nanoda's own pretty-print of `circuit_lower` matches the statement checked in §2.
- Negative control (stronger than Robin's): an export of a planted FALSE theorem (`NegA.bad : False`
  with value `True.intro`, added with the Lean kernel skipped) → nanoda exit 101,
  "assertion failed: self.def_eq(u, v)" in its declaration type check — i.e. rejected.

## Verdict, updated (2026-12-07)
**Confirmed as formally stated by two independent kernel implementations** — Lean's C++ kernel
(`leanchecker --fresh`, control-validated) and nanoda (Rust), on proof data that is byte-identical to
what Robin checked. The shared-kernel caveat is removed. Remaining shared trust: the Lean elaborator
and lean4export that produced the data (a kernel check of the export still validates whatever it
contains), Mathlib cache, Robin's source file for the Boolean corollary (statement checked in §2).
Still needed: human expert review of the mathematics. Scope unchanged (n = 2w·2^w; σ non-explicit;
element distinctness is in P).

## nanoda coverage rerun (2026-12-21 Pacific / 2026-12-22 UTC, run 50980391477) — record-level + mutation controls
Why: after the AA/OSF audits (Dec 17–20) the lab's standard is that a nanoda pass counts only with record-level
coverage and a targeted mutation control; the 2026-12-07 nanoda pass above predates both. Workflow
`audit-element-distinctness-nanoda-v2.yml` (same pins as v1; audit-generic.yml does not fit because Robin's file is
copied into openai/math). One job, ~30 min, public repo. Full log: `results/ed-coverage-50980391477.log`.
- Rebuild + export again **byte-identical to Robin's published export** (sha256 e5390fa9…7d04), 8,751,417 lines.
- `tools/export_coverage.py`: 45,579 declaration records; "RECORD <name>: thm" for all five exported names
  (`circuit_lower`, `manyList_unfolded`, `manyList_full_unfolded`, `upper`, `tagged_hard`); "RECORD coverage: OK".
  Record count 45,579 = nanoda's "Checked 45579 declarations with no errors" (main, exit 0, 24 s).
- Negative control `NegA.bad : False`: panic src/tc.rs:1006:71 "assertion failed: self.def_eq(u, v)", exit 101.
- Pair mutation: `circuit_lower` → donor `tagged_hard` was refused by the tool (donor record after target), so the
  swap ran: **`tagged_hard`** (line 8,751,417, the LAST line of the export) given `circuit_lower`'s proof term, one
  line differing. nanoda (1 thread, RUST_BACKTRACE=1): panic tc.rs:1006:71 def_eq, frame 3
  `ExportFile::check_declar`, exit 101. Since nothing follows that record, the rejection is of `tagged_hard` itself.
- Headline mutation (`auto` donor): **`circuit_lower`** (line 8,739,404) given the proof term of
  `ListDistinctExposition.circuit_dnet` (line 8,738,462) → same panic site, frame 3 `check_declar` (grep-filtered
  backtrace of a release/LTO build), exit 101. **Attribution to `circuit_lower`'s own record is NOT yet shown.**
  ~12,000 export lines follow it (incl. `tagged_hard`); a later declaration whose check reduces a term with
  `circuit_lower` as major premise (e.g. a recursor on its `Nat.le` proof) could delta-unfold the mutated proof and
  fail at the same tc.rs:1006 site — proof irrelevance does not cover that (reviewer 2026-12-21, High). Also assumed,
  not verified: 1-thread check order = file order (IndexMap). Pending: rerun with `muta` truncated right after the
  target line (export is topologically ordered), which must still be rejected.
- The two mutants use different donors and targets, so they are separate tests.
- Single run; the in-run "GATE" lines were added after dispatch (commit 837f9eb, after dispatch; not in this run's workflow).

**Effect on the verdict:** unchanged in substance ("confirmed as formally stated by two kernel implementations"),
now with record-level coverage for all five exported theorems and a clean mutation control on `tagged_hard` (last
export record, so the rejection is of that record — the OSF standard). This shows nanoda does check theorem values
in this export. The headline `circuit_lower` mutant was rejected, but attribution to its own record is pending the
truncated rerun; `manyList_unfolded`, `manyList_full_unfolded`, `upper` have record coverage only. Panic site
equality, not type-id inequality, is the evidence that the donor types differ in fact. Shared inputs remain: the same elaborated declarations via lean4export
(trusted), Mathlib cache, Robin's source file. Still needs human expert review of the mathematics; element
distinctness is in P, so no bearing on P ≠ NP.

## Headline attribution rerun (2026-12-22 Pacific / 2026-12-23 UTC, run 51255474740) — truncated mutation `mutt` + positive control `maint`
Why: the 2026-12-21 reviewer (High) noted that the rejection of the full headline mutant (`muta`) need not come from
`circuit_lower`'s own record, because a later declaration could unfold the mutated proof. Same pins as run 50980391477; the workflow changed since
(837f9eb GATE lines, 30-min cap, anchored grep; 9fa5c25 `mutt`; 5ea7289 `maint`, the commit this run checked out): `mutt` = `muta` cut after the target line (8,739,404 of 8,751,417) and `maint` =
the same prefix of the UNmutated export. One job, public repo.
Log: `results/ed-mutt-51255474740.log`.
- Export again byte-identical to Robin's (sha256 e5390fa9…7d04); RECORD coverage OK; main "Checked 45579 declarations
  with no errors" exit 0; NegA rejected (tc.rs:1006:71 def_eq, exit 101). Same donors as last run (pair: `tagged_hard`
  given `circuit_lower`'s proof; auto: `circuit_lower` given `circuit_dnet`'s proof, donor line 8,738,462).
- **maint: "Checked 45551 declarations with no errors", exit 0** (45,579 − 45,551 = 28 records follow the target).
- **mutt: panic line "panicked at src/tc.rs:1006:71:" immediately followed by "assertion failed: self.def_eq(u, v)";
  backtrace frame 3 `ExportFile::check_declar`; exit 101.** maint and mutt differ in exactly 1 line (logged count); that it is the
  target line is inferred (the mutation tool changed only that line and re-read 1 differing line; truncation keeps it
  last), not logged. maint ran with 2 threads, mutt with 1. The grep-filtered release-build backtrace does not name
  the declaration being checked.
- mut and muta also rejected at the same site, as before. In-run GATE lines: maint PASSED, mut/muta/mutt REJECTED.

**Argument and what it rests on.** maint passes, so every declaration up to and including the original target
type-checks as a self-contained file. mutt is maint with only its last line changed. Nothing follows that line, and
earlier declarations cannot refer to a constant exported after them **if** the export is in dependency order. So the
rejection is nanoda checking `circuit_lower`'s own (mutated) record. Assumptions not mechanically checked in this run:
(a) dependency order of the export, i.e. no record before line 8,739,404 refers to `circuit_lower` (maint passing
does not show this, because in maint the target is present); (b) maint's 45,551 equals the number of declaration
records in the prefix (not counted independently); (c) that tc.rs:1006 is the value-vs-type check (from reading
nanoda @7aa17cf on 2026-12-19; its other callers are argument checks in inference; supporting: NegA, a theorem
whose value does not match its type, panics at the same site). After this run, tools/prefix_check.py
(checks (a) and counts (b)) and a tightened GATE were added to the workflow (review 2026-12-22); they have not run yet.

**Effect on the verdict:** unchanged in substance (confirmed as formally stated by two kernels, shared inputs). The
headline `circuit_lower` mutation control is now attributed to its own record **conditionally**: pending a run of
prefix_check.py for (a)/(b); (c) rests on our source reading. Mutation-tested:
`circuit_lower`, `tagged_hard` (2 of 5); the other three have record coverage only. Still needs human expert
review of the mathematics. Not related to P ≠ NP (element distinctness is in P).

## Prefix-check rerun (2026-12-23 Pacific / 2026-12-24 UTC, run 51517009231) — checks (a) and (b) of the previous section
Same pins and workflow as run 51255474740 plus tools/prefix_check.py and the tightened GATE (commit d0f9d3b, the
commit this run checked out; first run of both). One job, ~30 min, public repo. Log: `results/ed-prefix-51517009231.log`.
- Export byte-identical to Robin's again (sha256 e5390fa9…7d04); RECORD coverage OK; main "Checked 45579 declarations
  with no errors" exit 0; neg rejected. Donors as before (pair: `tagged_hard` given `circuit_lower`'s proof; auto:
  `circuit_lower` given `circuit_dnet`'s proof, donor line 8,738,462).
- prefix_check.py on the unmutated export: exactly one declaration record named `ListDistinctExposition.circuit_lower`,
  a `thm` at line 8,739,404; "PREFIX const refs scanned before target: 83730 (must be > 0)" (the `const` key is
  parsed); **"PREFIX refs to target before its line: 0"**; PREFIX_DECLS = 45,551; "PREFIX check: OK".
- **Logged now (was inferred):** "mutt/maint: truncated to 8739404 lines; lines differing: 1 (diff hunks: 8739404c8739404 )".
- maint (1 thread): "Checked 45551 declarations with no errors", exit 0. mutt: "panicked at src/tc.rs:1006:71:" then
  "assertion failed: self.def_eq(u, v)", backtrace frame 3 `ExportFile::check_declar`, exit 101.
- In-run GATE (job passed): "GATE prefix: OK", "GATE diff: only line 8739404 differs", "GATE maint: PASSED, checked
  45551 = 45551 prefix records", "GATE mut/muta/mutt: REJECTED at tc.rs:1006 def_eq (exit 101)".

**What this settles.** (a) No record before the target line contains a `const` node naming `circuit_lower`, so no
earlier declaration can unfold the mutated proof (checked by our tool on the export for `const` references, not just assumed from export
order; other name fields such as `all` lists, `proj` type names and rec-rule ctors are not scanned, but for a theorem
target none of them can make another declaration unfold its proof). (b) nanoda's maint count equals the prefix's declaration-record count as counted by our tool (same convention that
matched nanoda's 45,579 on main, so a calibrated size check, not proof that the same set was checked). (b) is not
needed for attribution: given (a) and one changed line, every other declaration nanoda checks in mutt has the same
inputs as in maint. With maint passing and mutt differing from it only in its last line
(the target record), the mutt rejection is nanoda rejecting `circuit_lower`'s own mutated record.
**Still resting on:** (c) our reading of nanoda @7aa17cf that tc.rs:1006 is the value-vs-type check (NegA, a theorem
whose value does not match its type, panics at the same site); the backtrace not naming the failing declaration (attribution is by the argument above);
the correctness of prefix_check.py itself (synthetic
tests + review, not formally verified); lean4export as trusted (shared inputs for both kernels).

**Effect on the verdict:** unchanged in substance (confirmed as formally stated by two kernels, shared inputs). The
headline `circuit_lower` mutation control is now attributed to its own record, subject only to (c) and the tool
caveat above (the word "conditionally" of the previous section is dropped for (a)/(b)). Mutation-tested: `circuit_lower`,
`tagged_hard` (2 of 5). Still needs human expert review of the mathematics. Not related to P ≠ NP (element
distinctness is in P).
