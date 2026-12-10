# Audit: Ni et al., prime-algorithm v0.1-verified (exact prime counting / summing / finding in time N^{o(1)})

Status: **IN PROGRESS** (statement read done; outside replay dispatched 2026-12-10)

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

## Step 4: replay (pending)
- Workflow `audit-ni-primes.yml` (dedicated: the project's bootstrap, then our audit module with
  collectAxioms + type ascriptions + #print of the defs, planted-false controls,
  `leanchecker --fresh`, lean4export v4.33.1 + nanoda with control). Lean 4.33.1 has no
  `lake comparator`, so the term-level statement match is our ascription instead.

## Verdict
Pending.
