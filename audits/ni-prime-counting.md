# Audit: Ni et al., prime-algorithm v0.1-verified (exact prime counting / summing / finding in time N^{o(1)})

Status: **COMPLETE 2026-12-10: confirmed as formally stated** (Lean kernel `--fresh` + nanoda, controls
rejected; pin check clean, Step 5).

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

## What is checked vs trusted
- Checked: the full proof closure of the three endpoints, by two independent kernels, with only
  the three standard axioms; the endpoint types are the MainResults Props.
- Trusted: (a) that Mathlib's `Turing.TM2` / `FinTM2` / `TM2OutputsInTime` definitions mean what
  they say (read in Step 2 and by the reviewer, not machine-checked against a textbook model);
  (b) the Lean toolchain build and lean4export (shared by both kernel checks); (c) the bootstrap
  fetched the stated revisions unmodified — checked after bootstrap in Step 5 (clean), not after build; (d) the cached Mathlib oleans match Mathlib
  source at 0df444a3; (e) the planted-false control is one import away, so it shows `--fresh`
  re-checks imports, not by itself that every module was reached (27 min / 6.7 GB is consistent).
- Not formalized: the paper's informal prose, the concrete constant C (only existence is proved),
  and any machine size. "N^{o(1)}" is our reading of timeBound (exponent ≈ C/√(log₂ log₂ N) → 0).

## Verdict
**Confirmed as formally stated**: Lean proves, under the trusted base above, that for some fixed finite-control multi-stack machine (Mathlib TM2,
finite alphabets) and constant C, for every N the machine outputs Σ_{p≤N} p, π(N), and a prime in
(N, 2·max(N,1)] respectively within ⌊C·2^(C·b/√log₂(b+2))⌋ steps, b = bit length of N, i.e.
N^{o(1)} time (in input length b: 2^{Θ(b/√log b)}, superpolynomial). Caveats: existential C (no explicit constant, could be astronomically large);
trust in Mathlib's TM2 time model as a faithful step count; one shared Lean build for both kernels; item (d) (cached
Mathlib oleans match source).
This is a number-theory / algorithms result; it has no bearing on P vs NP.
