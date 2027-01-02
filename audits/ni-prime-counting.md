# Audit: Ni et al., prime-algorithm v0.1-verified (exact prime counting / summing / finding in time N^{o(1)})

Status: **COMPLETE 2026-12-10: confirmed as formally stated** (Lean kernel `--fresh` + nanoda, controls
rejected; pin check clean, Step 5). Coverage rerun 2026-12-31 (Step 6): export byte-identical, pins clean after build,
headline controls rejected for primeSum/primeFinding; primeCounting control was void (donor = its proof). Rerun 2027-01-01
(Step 6b, run 53094556670): GATE: ALL OK — headline controls rejected for all three endpoints.

## Source
- Repo: github.com/6teamFurina/prime-algorithm @ febd5a596af595db5d91495d110c92bcc827f66d
  (tag v0.1-verified), Lean 4.33.1, Mathlib 0df444a3.
- Assembled by the project's `scripts/bootstrap.py` from pinned sources:
  anthropics/formal-math @ 16a5ce41 (`eth/`, Anthropic's ETH-refutation counting engine) and
  xennygrimmato/eth-hamiltonicity @ 41935962 (Tulsyan's bridge library), plus the project's
  own `formal/unified` (PrimeAlgorithm) and `formal/independent` (specs + endpoints).
- Author's own checks (README): `leanchecker --fresh` and Comparator with Lean + nanoda kernels,
  on one host (macOS). README: "All verification remains on one host unless another party
  reproduces it." Ours is that other party.

## Step 1: exact statements (`formal/independent/PrimeIndependent/MainResults.lean`, imports Mathlib only)
With b = (Nat.bits N).length and
`timeBound C N = ⌊C · 2^(C·b / √(log₂(b+2)))⌋₊`:
- `ExactPrimeSum`: ∃ machine M, ∃ C, all stack alphabets finite, and ∀ N, M on input bits(N)
  halts within timeBound C N with output bits(Σ_{p ≤ N prime} p).
- `ExactPrimeCounting`: same, output bits(Nat.primeCounting N).
- `ExactPrimeFinding`: same, output bits(p) for some prime p with N < p ≤ 2·max N 1.
Endpoints `PrimeIndependent.primeSum_time / primeCounting_time / primeFinding_time` prove
these three Props.

In terms of N: 2^(C·b/√log b) = N^{Θ(C/√(log log N))} = **N^{o(1)}**.

## Step 2: definitions (read 2026-12-09)
- Machine: Mathlib `Turing.TM2ComputableAux Bool Bool` over `FinTM2`. FinTM2 requires
  finitely many stacks (`Fintype K`), finitely many labels (`Fintype Λ`), a **finite internal
  state** (`Fintype σ`), and a finite input alphabet; the statement additionally requires every
  stack alphabet finite (`∀ i, Finite (M.tm.Γ i)`). So there is no way to hide unbounded storage
  in the state: the model is a genuine finite-control multi-stack machine. (This closes the
  standard loophole for Mathlib TMs, where only the input alphabet is required finite.)
- Time: `Turing.TM2OutputsInTime` (Mathlib's timed halting relation), one step = one TM2
  statement block of the fixed program, i.e. O(1) primitive stack operations.
- Output: exactly `y` on the output stack, other stacks empty (Mathlib's convention).
- I/O encoding: `Nat.bits`, LSB first; N = 0 is the empty list. One machine and one constant C
  are fixed before N; every N including 0 and 1 is covered.
- `sumPrimes` and `Nat.primeCounting` are independent of the implementation.
- Finding: the prime witness is constrained independently (prime, N < p ≤ 2·max N 1).
- Reading verdict: the statements say what the README says. No vacuity found.
  To confirm by machine: our audit module ascribes each endpoint to the Mathlib-only Props
  (`example : ExactPrimeCounting := primeCounting_time`), so a mismatch would fail to elaborate.

## Adversarial review (subagent, 2026-12-10; statements only, no build)
No flaw found in the specification. Confirmed by reading: FinTM2 has Fintype K, Λ, σ; every stack
alphabet finite by hypothesis; `TM2.Stmt` is a finite inductive tree, so work per step is bounded by
a machine constant; `EvalsToInTime` means halting within ≤ t steps, at `haltList` (output stack
exactly y, other stacks empty, state reset); `timeBound` parses as ⌊C·2^((C·b)/√log₂(b+2))⌋ with
no division-by-zero edge (b=0 gives log₂ 2 = 1); C is fixed before N; `Nat.bits` LSB-first with
length `Nat.size N`; prime finding is pinned by the deterministic output (N=0 handled by max N 1);
Solution's three theorems have exactly the MainResults Props as types; Challenge imports only
MainResults. Mathlib-version risk: TM files at the pin 0df444a differ from HEAD only in imports and
proof internals. Low notes: pure existence of M and C (no size bound on either), stale "two
theorems" comments in engine.lakefile.toml.

## Literature / why this matters
- Prior best for exact π(N): Õ(√N) elementary (Hirsch–Kessler–Mendlovic, arXiv:2212.09857);
  analytic N^{1/2+o(1)} (Lagarias–Odlyzko 1987). Meissel–Lehmer N^{2/3}.
- Prior best deterministic prime finding in (N, 2N]: N^{1/2+o(1)} (Tao–Croot–Helfgott,
  arXiv:1009.3956 and Lagarias–Odlyzko); Polymath4's goal was N^{o(1)} or better.
- So the claim is far beyond the pre-Oct-2026 state of the art. It builds on the Oct 2026
  subexponential counting algorithms (Anthropic's ETH engine). A similar post-ETH wave exists
  (e.g. deterministic p^{o(1)} discrete-log claim, IACR ePrint 2026/3020, conditional).
- Here the counting engine is not assumed: it is part of the Lean closure being checked.

## Step 4: replay (Actions run 48458170817, `audit-ni-primes.yml`, 2026-12-10). Several steps run under `set +e`, so the evidence is the printed `exit:` lines, not step status.
- Checkout: febd5a596af595db5d91495d110c92bcc827f66d. SHA-256 of the three statement files:
  MainResults.lean cc0c773e…8bab, Challenge.lean 8252976f…f06c3, Solution.lean 2b597036…28c3.
- Source scan of `formal/`: four `sorry` hits, all in Challenge.lean (a comment on line 3 plus the
  three intended placeholders of Comparator's declaration-only challenge, not imported by the
  Solution); no `axiom` lines (regex misses e.g. `noncomputable axiom`; harmless given the checks below). (The scan does not cover the externally fetched sources; the axiom
  check and kernel replays below do.)
- Bootstrap (project's script) reported Lean 4.33.1 (commit 819816b2), anthropics/formal-math @
  16a5ce41, xennygrimmato/eth-hamiltonicity @ 41935962, Mathlib 0df444a3 (Mathlib oleans from
  the cache: the kernel replays re-check that they type-check, NOT that they match Mathlib source).
- Build of `PrimeIndependent.Solution`: success, 9,743 jobs, 46 min 49 s, 6.2 GB peak RAM.
- Our audit module (`AuditNi.lean`, imports Solution and MainResults only):
  - `collectAxioms` for all three endpoints: [propext, Classical.choice, Quot.sound].
  - `example : ExactPrimeSum := primeSum_time`, likewise Counting and Finding: elaborated; `#check`
    prints each endpoint's type as the named MainResults constant (`ExactPrimeSum` etc.).
  - `#print ExactPrimeCounting`, `timeBound`, `Outputs` (Sum and Finding were not printed; their
    source text was read in Step 1 and by the reviewer): printed text matches Step 1–2 reading
    (∃ M C, finite stack alphabets ∧ ∀ N, Outputs M N.bits N.primeCounting.bits (timeBound C N);
    timeBound C N = ⌊C·2^(C·|bits N| / √(logb 2 (|bits N|+2)))⌋₊; Outputs = Nonempty TM2OutputsInTime).
- Controls: planted false theorem (`NegA.bad : False`, added with kernel checking skipped) one import
  away: plain `leanchecker` exit 0 (as expected), `leanchecker --fresh` exit 1 (rejected).
- **Lean kernel full-closure replay**: `leanchecker --fresh AuditNi` exit 0, 27 min 12 s, 6.7 GB.
- **Second kernel**: lean4export (tag v4.33.1 does not exist: `couldn't find remote ref`; built master
  @ 26cd00e9 with toolchain v4.33.1) of the three endpoints' closure (691 MB, SHA-256
  e2e01958…7356); nanoda @7aa17cf with permitted axioms [propext, Classical.choice, Quot.sound]:
  "Checked 80915 declarations with no errors", exit 0. Control export of `NegA.bad`: nanoda panics
  (`assertion failed: self.def_eq(u, v)`), exit 101 (rejected).
- Independent replay elsewhere: a web search (2026-12-10) found the paper's mirrors but no
  report of an outside replay; the README says verification was on one host. To our knowledge
  this is the first outside replay, but we have not searched exhaustively.

## Adversarial review of the replay verdict (subagent, 2026-12-10)
No fatal issue; all numbers, hashes and exit codes match the log. Fixed: lean4export tag misstated
(fell back to master 26cd00e9); overclaim that the kernel replay validates cached Mathlib oleans
against source; "all steps success" is weak evidence under `set +e`; sorry-scan wording; verdict
phrasing. Raised (SHOULD-FIX): the workflow filters lake's "has local changes" warnings, so a dependency
differing from its pin would go unnoticed. Checked in Step 5. (The reviewer counted 2 hits in the log;
both are the echoed workflow command text containing the filter string, not warnings. Because of the
filter we cannot tell whether real warnings occurred; hence Step 5.)

## Step 5: pin / local-changes check (run 48478848510, `audit-ni-pins.yml`, success)
Same bootstrap command as the replay, no build. Every git checkout it creates is at its pin with an
empty `git status` and empty diff: .cache/git/anthropic-formal-math @ 16a5ce41,
.cache/git/eth-hamiltonicity @ 41935962, and under external/eth-work/.lake/packages: mathlib
@ 0df444a3, batteries 4488d40d, aesop 3448c0bc, Qq 92c15be1, plausible b7eb3304, importGraph 16f02aa7,
proofwidgets 4be2e3d5, LeanSearchClient 5f4d51b8, Cli 6130a478 — matching external/eth-work's
lake-manifest.json. The project checkout itself is clean. SHA-256 at that Mathlib checkout:
Computability/TuringMachine.lean 116d1229…90de, Computability/TMComputable.lean ac7114fa…50f5,
NumberTheory/PrimeCounting.lean 1e16d828…27f7.
Residual: the replay's build step (untrusted lakefiles run) could in principle modify sources after
bootstrap; this job did not build. external/eth-work itself is an assembled copy, not a git
checkout, so its contents are covered only by the bootstrap script's own assembly.

## Step 6: coverage rerun (run 52908890558, `audit-ni-primes-coverage.yml`, 2026-12-31 UTC; log results/ni-cov-52908890558.log). Run status: failure (GATE FAILED, explained below).
- Pins: lean4export built at the pinned full SHA 26cd00e9…a717 (no fallback); Lean 4.33.1 (819816b2); build 9,743 jobs,
  29 min. Lake "has local changes" lines printed (not filtered): 0 in the build log, 0 in the `--fresh` log.
- Pin report AFTER the build (closes Step 5's residual): every git checkout at its pin with empty tracked-file status and
  empty diff (anthropic-formal-math 16a5ce41, eth-hamiltonicity 41935962, mathlib 0df444a3, batteries, aesop, Qq, plausible,
  importGraph, proofwidgets, LeanSearchClient, Cli at the Step 5 SHAs); the three Mathlib file SHA-256s equal Step 5's.
  (external/eth-work itself is still an assembled copy, not a git checkout.)
- Axioms for all three endpoints: [propext, Classical.choice, Quot.sound]. Planted-false controls: plain leanchecker exit 0,
  `--fresh` exit 1. `leanchecker --fresh AuditNi` exit 0 (~28 min).
- Export exit 0, 690,789,105 bytes, **byte-identical to run 48458170817** (sha256 e2e01958…7356). RECORD coverage OK (thm records
  for all three endpoints); 80,915 declaration records = nanoda main "Checked 80915 declarations with no errors". neg rejected.
  Pairwise `mut` (primeCounting_time given primeSum_time's proof; first ordering refused by the tool because the donor came
  later, then swapped) rejected at tc.rs:1006 def_eq.
- Per-endpoint headline controls (auto donor; prefix check OK for each: one thm record, 0 earlier refs; GATE diff and
  field-level checks OK: only `thm.value` of the target line changed):
  - primeSum_time (donor sumPrimes_eq): muta and mutt rejected at tc.rs:1006; maint passed, 78,913 = prefix records.
  - primeFinding_time (donor primeFinding_TM_all_inputs): muta and mutt rejected at tc.rs:1006; maint passed, 80,915.
  - **primeCounting_time (donor PrimeCountMachine.primeCounting_TM_all_inputs): muta and mutt ACCEPTED** (exit 0,
    80,915 / 79,580 checked); maint passed, 79,580. Hence GATE FAILED.
- Explanation (checked in the source, Solution.lean at febd5a59, fetched 2026-12-31): the project's proof is literally
  `theorem primeCounting_time : ExactPrimeCounting := PrimeAlgorithm.PrimeCountMachine.primeCounting_TM_all_inputs`.
  The auto donor was exactly the constant the target's proof consists of, so the "mutated" value is that constant's own
  proof term. Its type must be def-eq to ExactPrimeCounting (else the original `:= donor` would not typecheck), so the
  mutated record is a correct proof and nanoda accepting it is the **correct** behaviour; this is a defect of our control (no mutation), not
  evidence against the kernel or the artifact. (Different type ids, which is all the tool checked, do not imply
  non-def-eq types.)
- What still covers primeCounting_time in this run: the pairwise `mut` changes only that record's value to primeSum_time's
  proof and nanoda rejected it; main passed and only that line differs. Attributing the rejection to the target itself
  additionally assumes no later record's check unfolds the theorem's value (true for Lean's kernel in ordinary use, not
  verified for nanoda); the mutt/prefix argument would remove that assumption.
- Fix (2026-12-31): tools/mutate_export.py auto mode now skips the donor when the target's proof term is that bare constant
  (mdata stripped). Tested on synthetic exports: bare-constant target → donor skipped; target applying the constant →
  donor kept. Deliberately narrow: a first version skipping every constant referenced in the proof would also have dropped
  this run's working donors (sumPrimes_eq and primeFinding_TM_all_inputs occur in their targets' proofs; reviewer).
  Rerun dispatched — see LOG.md.
- Verdict unchanged: confirmed as formally stated (two kernels, standard axioms, controls rejected for primeSum/primeFinding;
  primeCounting headline control pending the rerun). Not P vs NP.

## Step 6b: coverage rerun with fixed mutate_export.py (run 53094556670, same workflow at a499b641, 2027-01-01 05:28–06:53 UTC; log results/ni-cov-53094556670.log). Run status: success, GATE: ALL OK.
- Same pins as Step 6 (Ni febd5a59, nanoda 7aa17cf6, lean4export 26cd00e9…a717, no fallback). Build 9,743 jobs, 29 min;
  Lake "has local changes" lines: 0 (build), 0 (`--fresh`). Pin report after build: every checkout at its Step 5 SHA,
  empty status and diff; the three Mathlib file SHA-256s identical to Step 6's log (diffed).
- Axioms for all three endpoints: [propext, Classical.choice, Quot.sound]; endpoint types are the MainResults Props (MainResults.lean sha256 cc0c773e… unchanged from Step 4).
  Planted-false controls: plain leanchecker exit 0, `--fresh` exit 1. `leanchecker --fresh AuditNi` exit 0 (28 min 45 s, max RSS 10,723,024 KiB ≈ 10.2 GiB).
- Export exit 0, sha256 e2e01958…7356: third identical export (Steps 4, 6, 6b; this log compares with Step 4's sha, Step 6's log shows the same). RECORD coverage OK; nanoda main
  "Checked 80915 declarations with no errors"; neg rejected (exit 101); pairwise `mut` (swapped order, as in Step 6) rejected at tc.rs:1006 def_eq.
- Headline controls (prefix check OK for each: one thm record, 0 earlier refs; GATE diff and field checks OK):
  - primeSum_time: "bare constant: no"; donor PrimeIndependent.sumPrimes_eq (unchanged); muta/mutt rejected at tc.rs:1006; maint 78,913 = prefix.
  - **primeCounting_time: "bare constant: yes"; auto skipped PrimeAlgorithm.PrimeCountMachine.primeCounting_TM_all_inputs (the constant its
    proof is) and used donor PrimeAlgorithm.PrimeCountMachine.primeCounting_TM (line 12,516,089; type id 11956969 vs target 11957332);
    muta and mutt REJECTED at tc.rs:1006 def_eq; maint passed, 79,580 = prefix records.** This closes Step 6's void control.
    The donor is a thm record (auto mode only considers thm records, tools/mutate_export.py scan()), earlier in the file;
    only the target's thm.value changed (field check) and maint on the same prefix passed, so the rejection comes from
    checking the target's new value against its type. (def_eq failure = "not shown def-eq by nanoda", which is all the control needs.)
  - primeFinding_time: "bare constant: no"; donor PrimeAlgorithm.PrimeFindingMachine.primeFinding_TM_all_inputs (unchanged); muta/mutt rejected; maint 80,915.
- Workflow caveats (reviewer; none triggered here): the pairwise `mut` control is optional (GATE: ALL OK can print
  without it — it ran and was rejected in this run); maint gate `MC = PD` would pass if both were empty (both were
  78,913/79,580/80,915 here); AXIOMS lines are printed, not gated (nanoda's unpermitted_axiom_hard_error covers it).
- Every expectation written in NEXT.md before the run was met. Verdict unchanged, caveats unchanged; the primeCounting
  "pending" caveat of Step 6 is removed.

## What is checked vs trusted
- Checked: the full proof closure of the three endpoints, by two independent kernels, with only
  the three standard axioms; the endpoint types are the MainResults Props.
- Trusted: (a) that Mathlib's `Turing.TM2` / `FinTM2` / `TM2OutputsInTime` definitions mean what
  they say (read in Step 2 and by the reviewer, not machine-checked against a textbook model);
  (b) the Lean toolchain build and lean4export (shared by both kernel checks); (c) the bootstrap
  fetched the stated revisions unmodified — checked after bootstrap in Step 5 and after the build in Step 6 (both clean); (d) the cached Mathlib oleans match Mathlib
  source at 0df444a3; (e) the planted-false control is one import away, so it shows `--fresh`
  re-checks imports, not by itself that every module was reached (27 min / 6.7 GB is consistent).
- Not formalized: the paper's informal prose, the concrete constant C (only existence is proved),
  and any machine size. "N^{o(1)}" is our reading of timeBound (exponent ≈ C/√(log₂ log₂ N) → 0).

## Verdict
**Confirmed as formally stated**: Lean proves, under the trusted base above, that for some fixed finite-control multi-stack machine (Mathlib TM2,
finite alphabets) and constant C, for every N the machine outputs Σ_{p≤N} p, π(N), and a prime in
(N, 2·max(N,1)] respectively within ⌊C·2^(C·b/√log₂(b+2))⌋ steps, b = bit length of N, i.e.
N^{o(1)} time (in input length b: 2^{Θ(b/√log b)}, superpolynomial). Coverage: nanoda checked all 80,915 exported
declarations, and for each of the three endpoints rejected another theorem's proof substituted for its proof, both in the full
export and in the export truncated at that endpoint, whose unmutated version passes (Step 6b). Caveats: existential C (no explicit constant, could be astronomically large);
trust in Mathlib's TM2 time model as a faithful step count; one shared Lean build for both kernels; item (d) (cached
Mathlib oleans match source).
This is a number-theory / algorithms result; it has no bearing on P vs NP.
