# 07 — Track A: barrier + literature check of Tell OP3 (Karp–Lipton for P^NP)

Status: **DEPRIORITIZED 2026-12-13** — active expert area with a Nov 2026 paper at the frontier; no angle for
us. Not a dead end: no barrier rules out the statement, but relativizing (if the Wilson-type oracle exists) and
natural techniques are likely excluded.

## Statement of the target
Tell's open problem 3 (ideas/05): improve Karp–Lipton to NP ⊂ P/poly ⇒ PH ⊂ i.o.-P^NP/n. By Chen–McKay–Murray–
Williams (ECCC TR19-075, CCC 2019; abstract read 2026-12-13) this is **equivalent** to: P^NP ⊄ SIZE[n^k] for every
k. (Their abstract's sentence "unconditionally, the collapses are only to MA and not NP" refers to their other
results, C ⊂ P/poly ⇒ C ⊂ i.o.-NP/n^ε for C ∈ {⊕P, PP, PSPACE, EXP} assuming NP ⊄ SIZE[n^k]; the known
unconditional Karp–Lipton targets for NP ⊂ P/poly are classes such as S₂ᴾ, ZPP^NP, O₂ᴾ.)
This is far weaker than P ≠ NP (it is a fixed-polynomial circuit lower bound for P^NP).

## Literature found (2026-12-13)
1. **Hirsch–Volkovich, "The Ultimate Karp-Lipton Collapse", arXiv:2611.16096 (PDF dated Nov 4, 2026).** Read via
   fetch; first ~70% verbatim, the rest (incl. §7 open problems, App. A, App. B) only as a model summary.
   Verbatim-supported: NP ⊆ P/poly ⇒ PH = OM (a new generator–tester–decoder class), with OM ⊆ OMIN ∩ P^sOprMA ∩
   ZPP^ONP unconditionally; NP ⊆ P/poly ⇒ PH = OMIN = OL₂ᴾ; S₂ᴾ ⊆ P^prSBP unconditionally. They cite
   unconditional fixed-poly lower bounds for OL₂ᴾ (Hirsch–Volkovich–Williams 2026) and O₂ᴾ (GLV24), and state
   verbatim "Fixed-polynomial lower bounds for OM remain open." Summary-only (unverified): Corollary B.1 gives
   P^NP ⊄ SIZE[n^k] **conditional on** approximate counting in FP^NP; App. A says their collapse lemmas relativize.
   So the frontier: the collapse class keeps shrinking toward P^NP, and the last step (to P^NP itself, or a
   class inside it) is exactly the open problem.
2. **Chen–McKay–Murray–Williams 2019** (above): the equivalence; reduces OP3 to P^NP lower bounds.
3. **Range avoidance line** (search snippets only, not read): Ilango–Li–Williams STOC 2023 (iO, range avoidance,
   bounded arithmetic — ECCC TR23-038; fetch blocked by an unanswered permission); Huang et al. ITCS 2026 (range
   avoidance / remote point); demi-bits hardness of range avoidance (arXiv:2511.14061). Also relevant, from memory
   only (not re-read): Chen–Hirahara–Ren and Li (STOC 2024), near-maximum circuit lower bounds for S₂E via
   range avoidance. An FP^NP algorithm for the truth-table instance of range avoidance would give **E^NP**
   circuit lower bounds — an exponential-time statement, **not** P^NP ⊄ SIZE[n^k]; it is adjacent context, not a
   route to OP3 as stated. ILW23 reportedly gives cryptographic evidence against FP^NP algorithms for
   *general* range avoidance — **unverified here**.
4. **Aaronson, "Oracles Are Subtle But Not Malicious" (ECCC TR05-040; abstract read):** oracles where PP, and where
   ZPP^{||NP} and BPP^{||NP}, have linear-size circuits. The abstract does **not** give one for P^NP and does not
   mention Wilson 1985.

## Barrier check
- **Relativization.** Aaronson's oracle makes BPP^{||NP} ⊂ SIZE(n); P^{||NP} ⊆ BPP^{||NP} relative to every
  oracle, so relative to it P^{||NP} (non-adaptive queries) has linear-size circuits. This says nothing directly
  about P^NP with adaptive queries. Whether an oracle exists with P^NP ⊂ SIZE(n) (often attributed to Wilson
  1985) is **to verify**. If it exists, a relativizing proof of "P^NP ⊄ SIZE[n^k] ∀k" is impossible (the
  statement fails relative to it). For the Karp–Lipton form directly: relative to such an oracle, a relativizing
  collapse "NP ⊂ P/poly ⇒ PH ⊆ P^NP" would combine with the oracle's NP ⊆ P^NP ⊂ SIZE(n) to give Σ₂ ⊂ SIZE(n),
  contradicting Kannan's theorem (which relativizes). The claim that OP3 *as an i.o./advice collapse* needs
  non-relativizing tools additionally assumes the CMMW equivalence relativizes — not checked. The known collapses
  relativize (Hirsch–Volkovich App. A, summary-only).
- **Natural proofs.** It *is* an obstacle to natural arguments: if a PRF is computable by circuits of size n^c,
  a constructive, large property useful against SIZE[n^k] for some k ≥ c would break it, and the target needs
  every k. Kannan-style diagonalization avoids this because it is not natural (the property singles out one
  function, so it is not large). Any approach must be diagonalization-like or otherwise non-natural.
- **Algebrization.** Not checked (Aaronson–Wigderson not re-read). Open item if this is ever resumed.

## Decision
Deprioritized for the same reason as OP2: the precise route (shrink the collapse class until it lies in P^NP,
or get FP^NP approximate counting / range avoidance for truth tables) is being pushed by experts as of Nov 2026,
and the remaining step is the known hard core. This rests on verbatim text ("Fixed-polynomial lower bounds for
OM remain open"), not on the summary-only items (Corollary B.1, App. A). We have no tool that gives leverage here (no finite or
computational sub-question). Record, move on.

Possible spin-off (Track B, reading only): the Hirsch–Volkovich paper has no Lean artifact, so it is not an
audit target under our procedure.

## Adversarial review (separate subagent, 2026-12-13)
No Critical. Fixed: High — natural-proofs paragraph was wrong (RR does bite for "all k"); High — "no barrier"
wording conflated statements with proof techniques; Medium — relativization logic made explicit (Kannan
contradiction; CMMW relativization assumption flagged); MA-sentence context; range avoidance is about E^NP, not
P^NP; added CHR/Li 2024 (from memory, unread). Low — algebrization unchecked: **blocking item if OP3 resumed.**
