# Audit: Cruz, NTIME[t] ⊆ DSPACE[t/√log t] and NTIME[n] ⊊ DSPACE[n]

Status: **CONFIRMED AS FORMALLY STATED** (2026-12-10 UTC; two kernels, controls passed)

## Source
- Repo: github.com/SeniorMars/ntime.dspace @ f2cdebc43f851c1ed8f9d0d385b44f3b3293e926, subdir `lean`
- Toolchain: Lean v4.36.0-rc2
- Dependencies (pinned in lake manifest):
  - cslib @ 98f9a62ac1fafa0d5091bbd78bc24091c5923aab
  - cslib-frontier @ 628ad018a74a0d8743a1a628125137197d7d8065
- 194 Lean files in the project.
- The author reports runs of Comparator and two of their own checkers. This audit is an
  outside replay on separate hardware plus a second kernel (nanoda).

## Step 1: exact statements (from `NtimeDspace/Cross/Theorem.lean`, `GeneralFinal.lean`, `CountingFinal.lean`)

Linear case (namespace `NtimeDspace.Crossing`):
- `ntime_decidable_sqrtLog`: every A ∈ NTIME[n] has some C with A decided in simultaneous
  deterministic time 2^(C·(n/⌊√⌊log₂ n⌋⌋+1)) and space C·(n/⌊√⌊log₂ n⌋⌋+1).
- `ntime_subset_dspace_sqrtLog`: NTIME[n] ⊆ DSPACE[n/⌊√⌊log₂ n⌋⌋ + 1].
- `ntime_ssubset_dspace`: NTIME[n] ⊂ DSPACE[n] (strict).

General case, for t with ∀n, n ≤ t n:
- `ntime_subset_dspace_sqrtLog_general`: NTIME[t] ⊆ DSPACE[t/⌊√⌊log₂ t⌋⌋ + 1].
- `ntime_ssubset_dspace_general`: additionally needs `SpaceConstructible t`; NTIME[t] ⊂ DSPACE[t].
- Also: `ntime_ssubset_nspace_general`, `ntime_mul_sqrtLog_subset_dspace_general`,
  `exists_dspace_linear_ntime_lower_bound_general`, and (in `CountingFinal.lean`)
  `pptime_subset_dspace_sqrtLog_general`, `bptime_subset_dspace_sqrtLog_general`.

All 11 Comparator theorem names (from `comparator-cross.json` and `comparator-general.json`) are
included in our replay.

## Step 2: definitions checked by reading (textbook-faithful so far)
- Machine model (cslib `MultiTapeTM`): read-only input tape (only a head position), counted work
  tapes, write-only output list. Finite state set, binary alphabet. This is the standard
  sublinear-space model, so space bounds below n are meaningful.
- Space: sum over work tapes of the number of visited head positions; `RunsInSpace` bounds every
  computation path. The input tape is not counted (correct for this model).
- DSPACE[s]: ∃ c₁ c₂ t, `DecidableInTimeAndSpace` with space c₁·s(n)+c₂. Includes an O(·) factor
  and an additive constant, as in textbooks.
- NTIME[t]: `MultiTapeNTM.DecidableInTime`: all paths halt within the bound, and a ∈ A iff some
  path outputs [true]. Standard.
- Encoding: `encBits` on `List Bool` (identity-like binary encoding), so n is the input length.
- `SpaceConstructible s`: some binary, finite-state machine computes s(n) in binary within space
  c·s(n)+c. Note: unlike Sipser Def. 9.1 it does not require s(n) ≥ log n; for t(n) ≥ n this
  makes no difference.
- `⌊√⌊log₂ n⌋⌋` is `Nat.sqrt n.log2`; at n < 4 this is 0 or 1, and Lean's n/0 = 0, so the bound is
  n/0+1 = 1 for n=0,1 (harmless: finitely many inputs, absorbed by the constants c₂).

## Step 3: challenge files
- `NtimeChallengeCross.lean` / `NtimeChallengeGeneral.lean` restate the theorems with `sorry`,
  importing only cslib-frontier definitions. Our read: the challenge statements match the informal
  claim (Theorem 1.1 and Corollary 1.2(i)).
- The author ships `...Wrong.lean` negative controls (e.g. space bound n/log₂ n in place of
  n/√log n) that Comparator must reject. Good practice.

## Step 4: replay (run 48442211580, `audit-generic.yml`, ubuntu-latest, 2 cores)
- First dispatch (run 48441990732) cancelled by us: its audit imports left out `CountingFinal`.
- `lake build NtimeDspace`: 9,402 jobs, 30 min 13 s, no errors, peak 6.7 GB.
- Source scan: the word `sorry` appears only in the four challenge files
  (`NtimeChallenge{Cross,General}{,Wrong}.lean`), which are statement-only by design.
- `collectAxioms`: all 11 theorems → [propext, Classical.choice, Quot.sound].
- Controls: `leanchecker NegImportA` exit 0; `leanchecker --fresh NegImportA` exit 1. OK.
- **`leanchecker --fresh AuditGeneric`** (full closure of all 11, Lean v4.36.0-rc2 kernel):
  exit 0, 13 min 52 s.
- **nanoda** @7aa17cf6 on the lean4export (lean4export: tag v4.36.0-rc2 requested but absent upstream, so master as of 2026-12-10, 26cd00e9; see §4c) of the 11 theorems:
  "Checked 39117 declarations with no errors", exit 0, unpermitted axioms a hard error.
  Control: panic `self.def_eq(u, v)`, exit 101, as expected.

## Step 4b: `lake comparator --paranoid` with negative controls (run 48450790948, 2026-12-10)
`lake --no-cache comparator --config=<cfg> --paranoid`, Lean v4.36.0-rc2, bubblewrap sandbox.
- `comparator-cross.json` (3 theorems): **okay**; accepted by Lean paranoid, lean4lean, nanoda,
  con-leche (36,565 decls, --verified), con-ron (36,565), Lean default. 43 min 25 s.
- `comparator-general.json` (8 theorems): **okay**; same six kernels (37,458 decls). 13 min 42 s.
- Negative controls, all **rejected** as required:
  - `comparator-cross-wrong.json` → "Challenge and solution theorem statement do not match:
    ntime_subset_dspace_sqrtLog" (challenge has n/log₂ n in place of n/√log n).
  - `comparator-general-wrong.json` → statement mismatch on `ntime_subset_dspace_sqrtLog_general`.
  - `comparator-cross-sorry.json`, `comparator-general-sorry.json` → "Illegal axiom detected:
    sorryAx".
- So: term-level statement match against the challenge files is now machine-checked by us, and
  the tool demonstrably rejects a wrong bound and a sorried proof in this setup.
- Not covered by the configs: the PP/BP-time theorems in `CountingFinal.lean` other than the two
  in `comparator-general.json` (parity/mod/C=TIME versions); these were not in our scope.

## Step 4c: nanoda coverage rerun (run 52456169802, 2026-12-28 Pacific, `audit-generic.yml`)
Log: `results/cruz-cov-52456169802.log`. Job conclusion success (job metadata: started 05:24:37 UTC, completed
06:09:00 UTC, 2026-12-29; about 44 min). Workflow at lab commit 3a672f3 (first run: c4a2245).
- Inputs: same repo/commit (SeniorMars/ntime.dspace f2cdebc, subdir `lean`), Lean v4.36.0-rc2 (commit b35cb10),
  nanoda 7aa17cf6, same set of 11 theorems (reviewer compared the sorted lists). Differences from run 48442211580:
  theorem order (headline `ntime_subset_dspace_sqrtLog_general` listed FIRST; first run listed `ntime_decidable_sqrtLog`
  first), label (`cruz-ntime-dspace-cov`, so a new cache key), workflow version (adds coverage, mutation and GATE steps),
  and lean4export (next item). Cache miss; `lake build NtimeDspace` 9,402 jobs, 15 min 8 s.
- **lean4export was not pinned in either run (correction found by the reviewer, 2026-12-29).** The tag
  `refs/tags/v4.36.0-rc2` does not exist upstream: both logs show `fatal: couldn't find remote ref
  refs/tags/v4.36.0-rc2` (this log line 216; first run line 122), after which the workflow silently fell back to
  `refs/heads/master` while still printing "(requested refs/tags/v4.36.0-rc2)". `git ls-remote` of leanprover/lean4export
  on 2026-12-29: the only v4.36 tag is v4.36.0-rc1 (df81913…), and HEAD is cd26dd8c…452b = this run's commit. So the
  first run used master as of 2026-12-10 (26cd00e9…a717) and this run master as of 2026-12-28 (cd26dd8c…452b).
  §4's "lean4export at tag v4.36.0-rc2" is corrected accordingly. The other saved run logs (AA, OSF, UGC, VP≠VNP, Goel,
  TC0) show no such fallback; their tags exist. Workflow now prints a loud "TAG NOT FOUND" line on fallback.
- Axioms: all 11 theorems [propext, Classical.choice, Quot.sound] (same as §4).
- Controls: `leanchecker NegImportA` exit 0; `--fresh NegImportA` exit 1. `leanchecker --fresh AuditGeneric`
  exit 0, 14 min 36 s (Lean kernel, full closure; first run 13 min 52 s).
- Export: 356,778,480 bytes, sha256 19950dde…e15e, 6,805,580 lines. First run: 356,879,282 bytes, sha256
  daee995e…0757. **Not byte-identical**; two known input differences (lean4export master commit, theorem order);
  the files were not diffed, so the byte-level cause is not determined. nanoda main "Checked 39117 declarations with no
  errors", exit 0, in both runs; in this run the RECORD scan also counts 39,117 declaration records (compared by hand,
  not by a gate). RECORD coverage OK: all 11 targets are `thm` records.
- NegA (False with a bogus proof): nanoda panic at tc.rs:1006:71 `self.def_eq(u, v)`, exit 101.
- Headline control: auto donor `NtimeDspace.Crossing.generalSimulation` (line 5,750,112, earlier than the target,
  type id 633194 vs the target's 5525062; value 5525069 -> 5525051). Target `ntime_subset_dspace_sqrtLog_general` at line 5,750,132 of
  6,805,580. prefix_check: 58,786 const refs scanned before the target, 0 refer to it; PREFIX_DECLS 35,086.
  maint (unmutated prefix up to and including the target line; PREFIX_DECLS counts
  the target) "Checked 35086 declarations with no errors", exit 0 = PREFIX_DECLS. mutt (mutated prefix)
  and muta (full mutated file) both panic at tc.rs:1006:71 `self.def_eq(u, v)`, exit 101, frame
  `nanoda_lib::util::ExportFile::check_declar`. GATE diff: only line 5,750,132 differs (maint vs mutt).
- Pairwise `mut` (optional): first order refused by the tool (donor after target), swapped order mutated
  `ntime_decidable_sqrtLog` with the headline's proof term; rejected at tc.rs:1006 def_eq, exit 101.
- GATE lines: prefix OK, diff OK, maint PASSED 35,086 = 35,086, mut/muta/mutt REJECTED at tc.rs:1006 def_eq; no
  "GATE: FAILED" line, and the step succeeded.
- Reading: nanoda's main pass now has record-level coverage of all 11 theorems, and the headline mutation shows that
  nanoda actually checks the headline proof term against its type (attribution by the prefix argument: everything
  before line 5,750,132 is identical in maint and mutt and does not refer to the target). This is one mutant, not a
  proof of nanoda's soundness; the export (and elaborator) is shared with the Lean kernel run ("two kernels, shared
  inputs"). The export differs from the first run's, so this run's nanoda result is about this export. The argument
  assumes nanoda is deterministic (it runs single-threaded for these files).

## Literature (searched 2026-12-09)
- Classical: Hopcroft–Paul–Valiant (JACM 1977) DTIME[t] ⊆ DSPACE[t/log t]; Williams (STOC 2025)
  DTIME[t] ⊆ DSPACE[O(√(t log t))]. Neither covers nondeterministic time; the trivial bound is
  NTIME[t] ⊆ DSPACE[t].
- Ben Daniel, arXiv:2611.01884 (Nov 2026), cites Cruz's draft of 1 Nov 2026 ("Nondeterministic
  Linear Time Is Strictly Contained in Deterministic Linear Space") as giving
  NTIME(T) ∪ coNTIME(T) ⊆ DSPACE(T(log log T)²/√log T), built on the tensor-network #SAT
  algorithm from the Oct 2026 ETH-refutation preprints (OpenAI; Anthropic hexagon:2610.00577;
  Kintali's simplified proof). Ben Daniel removes the (log log T)² factor and extends to
  bounded-error/quantum time. Ben Daniel does not say Cruz's work is Lean-formalized and does not
  say whether NTIME[n] ⊊ DSPACE[n] was known before.
- **Finding (minor, scope):** the Lean statements at commit f2cdebc claim t/√log t with no
  (log log t)² factor, i.e. stronger than the draft Ben Daniel cites. So the repo was updated
  after 1 Nov (plausibly adopting Ben Daniel's accounting). Any write-up should cite the commit,
  not the 1 Nov draft, for the bound.
- Strassle–Subercaseaux arXiv:2611.11832: NTIME[t] ⊆ DTIME[2^{O(t/√log t)}] (time, not space).
- Note: the Lean proof is self-contained; it does not assume the unrefereed ETH preprints as
  hypotheses (the main theorems have no extra hypotheses besides n ≤ t(n), and for strictness
  space-constructibility). If the replay passes, the unrefereed status of those preprints does
  not affect the formal result.
- Not yet checked: whether NTIME[n] ⊊ DSPACE[n] was previously known by another route. We
  believe it was open (it would follow from any o(n)-space simulation plus the space hierarchy
  theorem, and none was known), but this needs an expert's confirmation.

## Adversarial review (subagent, 2026-12-09; statements only, no build)
No critical or high findings. Checked: `Cfg` has exactly state / inputPos (bounded by n+2) /
work tapes / positions / output, no hidden registers; the transition never reads the output and
never writes the input; State is `Finite` everywhere (NTM, DTM, NSPACE, BPTIME); NTIME requires
all paths halted by c₁·t+c₂ with acceptance = some path outputs [true]; DSPACE needs a total
decider with output [b]; `encBits` is the identity embedding; `⊂` is strict on the same type.
Informational: (a) strictness follows from ⊆ plus the space hierarchy, so the real content is the
⊆ result; (b) the general inclusion assumes **no** constructibility of t, which is an unusually
strong form and worth flagging to an expert; (c) n ≤ 1 edge case absorbed by constants.

## Open questions for the attack step
- The general strict separation assumes space-constructibility of t; check that the linear case
  discharges it (n is trivially space-constructible).

## Verdict
**Confirmed as formally stated** by our --fresh + nanoda replay (nanoda coverage and headline
mutation control added in §4c, run 52456169802) and by `lake comparator
--paranoid` (six kernels, statement match, four negative controls rejected); no non-standard
axioms. In plain words: in the cslib multitape model, Lean checks that nondeterministic time t
(t(n) ≥ n) fits in deterministic space O(t/√log t), and that NTIME[n] is strictly smaller than
DSPACE[n]; also PP-time and BPP-time versions. No errors found. The formal check is not a judgement of
novelty or significance: the mathematics is a candidate for expert review.

Caveats for a reader:
1. This is a formal check, not a refereed paper. The proof builds on the Oct 2026 tensor-network
   counting algorithms, but those are re-proved inside the Lean closure, not assumed.
2. The bound in the Lean (t/√log t) is stronger than the 1 Nov draft as cited by Ben Daniel
   (t(log log t)²/√log t). Cite commit f2cdebc for the bound.
3. Novelty of NTIME[n] ⊊ DSPACE[n] as a new separation still needs an expert's word; we found no
   earlier proof in our search.
4. The inclusion holds for every t ≥ n with no constructibility assumption, which is an unusually
   strong form (flagged by our reviewer, not an error).
