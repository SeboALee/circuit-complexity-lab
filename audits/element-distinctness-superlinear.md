# Audit: superlinear circuit lower bound for element distinctness

**Claim:** every B2 Boolean circuit deciding element distinctness of 2^w records of 2w bits
(n = 2w·2^w input bits) has size Ω(n (log n)^σ) for some σ > 0.
**Source:** OpenAI, "The matrix multiplication exponent is nine-fourths" (24 Nov 2026),
Thm 2.2 (Lean: `BatchDescent.manyList`, openai/math); Boolean corollary `circuit_lower` by
Rickard Robin, github.com/rille111/matmul-9-4-listdistinct (commit 0556ffa, 26 Nov 2026).
**Audit date:** 2026-12-06. openai/math checked at commit 231fff3 (4 Dec 2026).
**Status: in progress. Not peer reviewed by anyone. No claim of correctness by us.**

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

## 3. Remaining gaps (open)
1. **Independent replay of the full kernel check.** So far only Robin reports checking the full
   closure. An independent replay (build openai/math at a pinned commit + Mathlib, run
   leanchecker on the full closure, check axioms) would remove reliance on one person's report.
   Needs a large download/build (Mathlib); needs Sebo's approval. Could run on GitHub Actions.
2. **Plausibility / expert review.** A superlinear bound for general B2 circuits would far exceed
   the linear frontier (4n preprint). Reviewer: this makes a subtle issue more likely than not
   — but if the statement is faithful (§2) and the kernel check replays, a "hidden problem"
   would have to be a Lean kernel bug. Expert review of the result's mathematical content is
   still needed for acceptance.
3. Two companion manuscripts the prose proof relies on: irrelevant to the formal claim if the
   kernel check covers the whole closure, but relevant to human understanding.
