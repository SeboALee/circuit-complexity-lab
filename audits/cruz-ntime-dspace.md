# Audit: Cruz, NTIME[t] ⊆ DSPACE[t/√log t] and NTIME[n] ⊊ DSPACE[n]

Status: **IN PROGRESS** (statement read done; replay and second kernel running)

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

## Step 4: replay (pending)
- Workflow `audit-generic.yml`, label `cruz-ntime-dspace`.
  - First dispatch (run 48441990732) was cancelled by us: its audit imports left out
    `CountingFinal`, so two theorem names would not resolve. Re-dispatched with imports
    `NtimeDspace.Cross.Theorem NtimeDspace.Cross.CountingFinal`.
- Planned: `#print axioms` (collectAxioms) for all 11; `leanchecker --fresh` with planted-false
  controls; lean4export + nanoda with control.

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
Pending.
