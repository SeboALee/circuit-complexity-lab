# State of play, 6 Dec 2026 — the field is moving fast, mostly via AI labs

Sources: kingy.ai "The race to solve P vs NP" tracker (read 2026-12-06); Mishra–Santhanam
ECCC TR26-260 rev. 1 (read in full, §1); pasqualepillitteri.it article on the OpenAI
matrix-multiplication preprint; cslib-frontier GitHub issue #4322. All items below are
**preprints / unreviewed** unless stated. Nothing here proves P ≠ NP; the tracker says
P vs NP remains open.

## Findings that change our plan
1. **Mishra–Santhanam 4n − O(log n) (B2, affine dispersers) was itself AI-elicited.**
   Their §1.6 AI disclosure: proof skeleton produced by AI tools over many rounds
   (3.125n → 3.5n → 4n), then verified and rewritten by the authors. They believe 4n
   is close to the limit of gate elimination.
   A community Lean formalization is already in progress (cslib-frontier issue #4322,
   PRs from late Nov 2026). → Track B as "push gate elimination" or "formalize M–S"
   is crowded and near its ceiling.
2. **Superlinear general-circuit bound claimed:** OpenAI's "The matrix multiplication
   exponent is nine-fourths" (24 Nov 2026, Thm 2.2) implies, per Daniel Weis's note
   (25 Nov), that element distinctness needs Ω(N (log N)^σ) two-input gates for some
   unspecified σ > 0. Lean checks reported by Weis and Rickard Robin. Caveats:
   unreviewed; relies on two unreviewed companion manuscripts; the
   tensor-network → Boolean circuit translation reportedly not independently checked;
   element distinctness is in P, so this cannot give P ≠ NP.
3. **Both OpenAI and Anthropic claimed VP ≠ VNP** (arithmetic circuits, 23 Nov 2026),
   with Lean artifacts replayed by outside checkers (e.g. Kim Morrison, Proofs & Reasons).
   Algebraic, not Boolean P vs NP.
4. **ETH-refutation claims** (deterministic subexponential counting for fixed-width
   formulas; OpenAI and Anthropic, 26–27 Oct 2026) with Lean artifacts.
5. A P ≠ NP draft (Voda, 3 Dec) already has a reported counterexample to a key step.

## What this means for us (honest)
- Labs are attacking exactly this area with thousands of agents. A nightly run on a
  2-core machine will not out-discover them.
- The community currently values **independent verification** of these AI claims:
  Lean replays, statement checks, audits of untrusted steps. Contributors who do this
  are named on trackers. This is a real, recognized contribution we can make.
- The most clearly identified gap: an independent check of the tensor-network → Boolean
  circuit translation behind the superlinear element-distinctness bound (item 2).

## Proposed pivot (top of NEXT.md)
Become an independent auditor of the 2026 AI-generated circuit lower bound claims,
starting with item 2. Any audit result (confirmation or found error) is reported to
Sebo only; he decides whether/how it is shared.

## Triage notes, 2026-12-11 (interactive)
- Mintpath/p-neq-np-lean (claims 2^Ω(n) circuits for HAM, i.e. P ≠ NP; Zenodo 19103649, Mar 2026):
  GitHub repo no longer publicly readable (clone asks for credentials). Cannot audit; noted only.
- Bhattacharjee, "Superlinear Wire Lower Bounds Toward P Versus NP" (preprints.org 202611.0576, v1):
  cN√log N wires for a language in E^NP, built on OpenAI's tensor-network counting theorem. No Lean
  artifact found; outside our Lean-replay pipeline. Wires, not gates.
- Guo, n² log log n for permanent circuits with valid division (arXiv:2609.29568): main theorem not
  Lean-formalized; Thm 6.3 conditional on OpenAI's unformalized Prop 7.3. Skip.
- Context (not our problem): Alpöge (Anthropic) RH/GRH Lean proof, 20 Nov 2026, certified by Lean FRO
  and Mathlib Initiative. A derivative "standalone edition" by Park Junhu (nllerpark/riemann-hypothesis-grh,
  d287beb) re-packages it with metaprogrammed `addDecl` endpoints; not audited (not P vs NP, already
  heavily checked upstream). If ever audited: leanchecker --fresh catches any kernel bypass.
