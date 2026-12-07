# Triage: Tomar, arXiv:2612.00720 (Ω(N√log N) linear-circuit gates for 2×2 Kronecker powers)

**Decision (2026-12-06): not audited — gap already documented by others.**
- The unbounded-depth Ω(N√log N) bound is stated *under a hypothesis* (marked conditional in
  the paper's own table), resting on a theorem from an OpenAI manuscript.
- arXiv:2612.05835 ("New Perspectives on Depth-2 Linear Circuits") already records that Tomar's
  Lean formalization verifies only the chain from assumed "price properties" to the bounds;
  neither the hypothesis nor the derivation of those properties is formalized [Tom26, App. A].
- Nothing new an independent replay would add beyond confirming the conditional chain.
Revisit if the underlying OpenAI theorem gets a formal proof or a full Lean release.
