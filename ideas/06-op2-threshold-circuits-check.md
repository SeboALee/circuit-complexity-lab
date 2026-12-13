# 06 — Barrier + literature check for the tentative Track A pick (Tell OP2: E^NP vs poly-size THR∘THR)

Date: 2026-12-11 (scheduled run). Status: **DEPRIORITIZED for Track A** (crowded expert frontier, no
realistic angle for us; not a mathematical dead end). Spin-off Track B candidate: audit Nag TR26-167.

## Statement of the target
Tell's open problem 2 (ideas/05): a function in E^NP that has no polynomial-size LTF∘LTF (= THR∘THR)
circuits. Route considered: Williams' algorithmic method (a non-trivial circuit-analysis algorithm for the
class ⇒ lower bound for NEXP or E^NP). This is far weaker than P ≠ NP; it would be a step on the circuit
lower bound road, not a resolution.

## Correction to ideas/05
ideas/05 said Chen–Williams (CCC 2019) need "a CAPP algorithm for poly-size MAJ∘MAJ in time 2^{n/n^{ω(1)}}".
That wording came from a summarising fetch and is wrong as stated. The CCC 2019 abstract (read today) says:
NEXP has no THR∘THR circuits would follow from "a non-trivial delta-error CAPP (or SAT) algorithm for
poly(n)-size THR o MAJ circuits, or a non-trivial 1/poly(n)-error CAPP algorithm for poly(n)-size MAJ o MAJ
circuits". The conclusion is about NEXP (not E^NP), and "non-trivial" (not a specific time bound).

## Literature found (2026-12-11; abstracts read via fetch agent unless noted)
1. **Chen, Tal, Wang**, "Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits", ECCC TR26-039
   (Mar 2026; STOC 2026 per DOI 10.1145/3798129.3800802, venue not independently checked). Abstract: "there is a
   function f ∈ E^NP that requires n^{2.5−ε}-size THR ∘ THR circuits for any ε > 0", via "a new
   2^{n − n^{Ω(ε)}}-time algorithm for estimating the acceptance probability of an XOR of two" n^{2.5−ε}-size
   THR∘THR circuits, then Williams' algorithmic method. **This is exactly our planned route, already executed
   by the leading experts, at the current frontier.** Previous gate bounds were sub-quadratic (Tamaki;
   Alman–Chan–Williams FOCS 2016, as cited there; also Kane–Williams STOC 2016, ~n^{1.5} gates / ~n^{2.5}
   wires for a function in P — from our earlier reading, not re-checked today).
2. **Chen, Williams**, CCC 2019 (LIPIcs 137, 19:1–19:43): equivalences between CAPP/SAT for THR∘THR and for
   MAJ∘MAJ / THR∘MAJ (quoted above); also suffices: non-trivial CAPP for XOR_2∘C, AND_2∘C or OR_2∘C.
   Item 1's XOR-of-two algorithm is analogous to this XOR_2∘C route; Chen–Williams conclude NEXP, while item 1
   concludes E^NP, so item 1 likely uses a different (E^NP-type) framework — not checked; name it only once read.
3. **L. Chen**, "Toward Super-Polynomial Size Lower Bounds for Depth-Two Threshold Circuits", arXiv:1805.10698
   (May 2018): fine-grained conditions, e.g. Thm 1.1: an n^2·poly(d)/log^{ω(1)} n deterministic algorithm for
   Z-OV, ℓ2-Furthest-Pair or Bichromatic ℓ2-Closest-Pair (polylog d) ⇒ NEXP has no poly-size THR∘THR circuits.
4. **D. Nag**, "Almost-Everywhere Near-Cubic Wire Lower Bounds for SYM∘THR and THR∘THR", ECCC TR26-167 (Sep
   2026, rev. 1). Claims an E^NP language with no THR∘THR circuit of ≤ b·n^3/log^12 n **wires** having agreement
   ≥ 1/2 + n^{-c}. The ECCC page carries a comment by Oded Goldreich that the text seems LLM-generated, is hard
   to read, and its core seems a reinterpretation of Chen–Tal–Wang counting wires instead of gates. Author
   claims a Lean 4 check (github.com/devnag/near-cubic-wires) and a further exponent-7/2 paper — **not fetched,
   unverified**. Wires vs gates: a THR∘THR circuit with s gates has at most about s(n+1) wires, so n^3/log^12 n
   wires implies only about n^2 gates (below Chen–Tal–Wang's n^{2.5}), while n^{2.5} gates implies only about
   n^{2.5} wires. The bounds are **incomparable**: Nag's is weaker in gates, stronger in wires, and claims
   almost-everywhere average-case hardness. An audit must find what, if anything, is new beyond Chen–Tal–Wang.
5. **C. Reitwießner**, "Improved Bounds for Depth-Two Threshold Circuits Computing Andreev's Function", ECCC
   TR26-330 (Nov 2026): Andreev's function only; worst-case Ω(n^{3/2}/log^2 n) gates, Ω(n^{5/2}/log^{5/2} n)
   wires (same exponents as Kane–Williams; "improved" is about log factors and upper bounds, as far as the
   abstract shows); Ω(n^2/log^3 n) gates for a sign-restricted bottom-weight class.
6. Unread lead: arXiv:2612.00720, "Depth-two lower bounds for inner product and Kronecker powers: composite
   moduli, threshold gates, and linear circuits" (title from search snippet only). Fetch needed a permission
   nobody answered in this run; not worked around.
7. Search did not surface any 2026 non-trivial CAPP for poly-size MAJ∘MAJ (search is not exhaustive). If one
   existed, it would give NEXP ⊄ THR∘THR via item 2 (that we would have seen it is a heuristic, not evidence).

## Barrier check (rule 3)
(Revised after the adversarial review below; items marked "verify" rest on memory, not on a source read today.)
- **Relativization.** Relativization concerns the proof technique: machines *and* circuits get the oracle.
  Leaving oracle gates out of the target does not avoid it. The algorithmic method's escape is that it uses
  non-relativizing ingredients — PCPs / succinct-SAT reductions and the easy-witness lemma — applied to the
  structure of the specific class. There are oracles relative to which NEXP has small circuits (Wilson-type
  results; Aaronson–Wigderson discuss NEXP vs P/poly) — exact citation to verify. Not claimed beyond this.
- **Natural proofs.** Williams ("Natural proofs versus derandomization", STOC 2013) — to verify: NEXP ⊄ C is
  equivalent to the existence of P-natural properties (constructive *and* large) useful against C. So this route
  is not non-natural; instead, any NEXP lower bound against THR∘THR would imply THR∘THR has no PRFs secure
  against 2^{O(n)}-time tests. The Razborov–Rudich barrier bites only if THR∘THR computes such PRFs; PRFs are
  believed to exist in small-constant-depth TC0 (Naor–Reingold), and we found no source settling depth 2
  (lead: Krause–Lucks, unverified). The equivalence is stated for NEXP; the E^NP target needs its own argument.
- **Algebrization.** Aaronson–Wigderson reportedly show that NEXP ⊄ P/poly requires non-algebrizing techniques
  (verify). Whether that applies to a restricted class like THR∘THR is, as far as we found, open; the
  algorithmic method's ACC0 instance is generally described as not algebrizing (verify). Not claimed either way.
- **Method-specific no-go.** Chen 2018 remarks that BP·UPP^cc lower bounds "seem quite hard", limiting a
  communication-complexity route; the algorithmic route's bottleneck is the algorithm itself (Chen–Tal–Wang's
  2^{n−n^{Ω(ε)}} saving shrinks as size → n^{2.5}). Known gate bounds stop near n^{2.5}, which is why
  polynomial size is the open frontier.

## Decision
The barrier picture does not rule the route out, but the literature check does for us: the exact route (CAPP
for XOR of two THR∘THR, then Williams) was carried out by Chen–Tal–Wang in 2026, and pushing past n^{2.5} gates
or to polynomial size is an expert open problem. We have no new algorithmic idea; a 40-minute-session program
would only re-derive known work. Deprioritized for Track A. Not added to DEAD_ENDS (no barrier kills it).

Concrete spin-off (Track B, rule-compliant; triage done 2026-12-12, see audits/nag-near-cubic-wires.md): **audit Nag TR26-167** — an AI-style claim with a claimed Lean
artifact and an expert's public doubt. Step 1 (statement read + Lean repo inspection) needs only reading; the
Lean replay needs Actions minutes (after the monthly reset).

## Adversarial review (subagent that did not write the file, 2026-12-11)
No Critical findings; decision judged to follow from the evidence; no overclaims or rule violations.
High (fixed): relativization paragraph reasoned wrongly (oracle-free target does not avoid the barrier);
Williams 2013 equivalence is with P-natural properties and is for NEXP, not E^NP. Medium (fixed): wires vs gates
bounds are incomparable, not "consistent"; Chen–Williams XOR_2 route concludes NEXP, Chen–Tal–Wang E^NP;
algebrization paragraph sharpened. Low (fixed): "widely reported" is a heuristic; dropped unsupported "which
is why depth 2 is live"; added Kane–Williams. Reviewer's own claims were from memory and are marked "verify".
