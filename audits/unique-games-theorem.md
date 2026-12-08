# Audit: OpenAI's Lean formalization of the Unique Games theorem (family 102)

**Claim:** for every fixed 0 < ε, δ < 1/2 there is a deterministic polynomial-time reduction from
(binary-encoded) 3SAT to unique games — fixed alphabet F₂^s, every constraint a translation,
nonempty unweighted simple bipartite instances — with value ≥ 1 − ε on satisfiable inputs and ≤ δ
on unsatisfiable ones. This is (a strong form of) Khot's Unique Games Conjecture as NP-hardness.
**Sources:** OpenAI, "The Unique Games Theorem" (preprint, 23 Sep 2026, released 6 Oct 2026);
Lean scope note `lean/docs/102.md`; challenge statement `lean/ComparatorChallenges/UniqueGamesTheorem.lean`
(239 lines; Comparator config `UniqueGamesTheorem.json`, permitted axioms propext / Quot.sound /
Classical.choice, **"enable_nanoda": false**); solution module `OAI.Computability.UniqueGames.Main`
(478 files under `lean/OAI/Computability/UniqueGames/`), theorem `OAI.UniqueGamesTheorem.theorem11`.
Audited at openai/math commit 231fff3 (4 Dec 2026), Lean 4.34.1, Mathlib d13f23b7.
**Status: in progress (2026-12-07). Not peer review.**

## 0. Prior independent checks found
- Ariel Elboim (github.com/lgboim/unique-games-short-proof, `lean_check/`), 9 Oct 2026, commit fd4aeeb:
  official Comparator run → "Your solution is okay!" (statement match + Lean-kernel replay);
  `#print axioms theorem11` → propext, Classical.choice, Quot.sound. Caveats in his own log:
  landrun sandbox "runs-but-not-enforcing" (the sandbox guards against malicious build code, not
  logic); Lean kernel only (nanoda disabled by the config). Older commit than ours.
- Tracker (kingy.ai, read 7 Dec): no independent replay listed for this entry.
- Human expert status (searched 7 Dec): Dana Moshkovitz, "On The Proof of The Unique Games Conjecture",
  ECCC TR26-353 (29 Nov 2026), states the conjecture was proved by OpenAI and explains the proof
  (outer PCP / inner code framework, new code); she disclosed AI-assisted reading. A Zenodo "AI and
  Mathematics Research: Monthly Report, October 2026" says specialists confirmed the UGC result.
  So mathematical acceptance is well under way; what is missing is an independent second-kernel check.

## 1. Statement faithfulness (DONE, by reading the challenge file and Mathlib)
- Unique game: `Instance q` = vertex count + nonempty list of constraints; each constraint has a
  source, target and a `PermutationTable` (forward and inverse tables with both inverse laws → a
  genuine bijection of the alphabet). Satisfied iff π(label(source)) = label(target). ✓
- Value: (number satisfied)/(number of constraints), as a real; multiplicities kept; `SimpleBipartite`
  additionally forbids parallel edges and fixes a bipartition. Unweighted. ✓
- Source problem: 3SAT with sparse variable names, encoded in binary; `decodeFormula` uses a canonical,
  prefix-free framing and rejects non-canonical names and trailing bits; `language` = decodes to a
  satisfiable formula. Malformed inputs are NO instances (soundness must hold for them too — fine). ✓
- Reduction object: alphabet q ≥ 2 and an identification Fin q ≃ F₂^s fixed BEFORE the input
  quantifier (so alphabet depends only on ε, δ); `construct : List Bool → Instance q`; every output is
  a translation instance (π(x) = x + shift in F₂^s). ✓
- Polynomial time: `Turing.TM2ComputableInPolyTime id gameBits construct` (Mathlib, Computability/
  TuringMachine/Computable.lean at d13f23b7): a bundled multi-stack Turing machine (`FinTM2`, finitely
  many stacks, labels and states; finite input alphabet), with a polynomial p such that on input x the
  machine halts within p(|x|) steps with output exactly gameBits(construct x). Mathlib's FinTM2 only
  requires the INPUT stack alphabet to be finite; the statement adds `FiniteAlphabet` (every stack
  alphabet finite), closing that looseness. Program statements are finite over finite state (each step
  runs one finite statement tree: O(1) work); the machine is a single structure field fixed before the
  input quantifier (uniform). Halting via `haltList` additionally requires all other stacks empty and the
  state reset — stricter, costs at most polynomial overhead. ✓
- Output encoding `gameBits`: unary words for vertices, q, #constraints, then per constraint source,
  target and the q table entries — uniquely decodable given these lengths, so the machine's output
  determines the instance. Unary encoding only makes the polynomial-time requirement stricter. ✓
- Completeness/soundness: ∀ input in language → ∃ labeling with value ≥ 1 − ε; ∀ input not in language
  → ∀ labelings value ≤ δ. ✓ Quantifiers: theorem11 : ∀ ε δ in (0, 1/2), Nonempty (BinaryGapReduction ε δ). ✓
- Reading: a Karp reduction from an NP-complete language with these gaps = NP-hardness of
  (1 − ε, δ)-Gap-UG on fixed alphabet = the UGC (in a strong form: affine/translation constraints over
  F₂^s, simple bipartite, unweighted). Restricting ε, δ < 1/2 loses nothing (small ε, δ are the content).
- Non-vacuity: since ε, δ < 1/2, δ < 1 − ε, so completeness and soundness exclude each other; the
  language has YES inputs (`[false]` = empty formula) and NO inputs (`[true]` fails to decode), so
  `construct` must genuinely separate them. Division by zero excluded by `nonempty`.
- Caveat: `Nonempty` + Classical.choice permits a non-constructive existence proof; the machine exists
  and is finite, but "explicit" (namespace name) should not be read as "constructed" unless the
  solution's term is inspected.
**Adversarial review (subagent, 2026-12-07): no fatal or significant issue; the two points above
(haltList strictness, non-constructive existence) added.** Pending: check that the solution's definitions
equal the challenge's (Comparator did this for Elboim at fd4aeeb; our job prints them at 231fff3).

## 2. Machine checks (running: Actions `audit-unique-games.yml`, run 47977117184, started 2026-12-08 03:13 UTC)
- Build `OAI.Computability.UniqueGames.Main`; source scan for sorry / axiom / native_decide /
  implemented_by / extern in the UniqueGames tree.
- Our own `collectAxioms` + `#check` of theorem11; `#print` of every definition in the challenge, from
  the solution environment, to compare with the challenge text.
- `leanchecker --fresh` (full closure) with the planted-false-theorem control.
- lean4export of theorem11's closure + **nanoda** (second kernel; never run on this result as far as we
  found), with planted-false-theorem control.

## 3. Significance (for any summary)
If correct, this is a major result in hardness of approximation (UGC open since 2002). It is NOT P ≠ NP:
it shows Gap-UG is NP-hard, i.e. approximating UG is as hard as NP, with no bearing on whether P = NP.
Formal verification addresses correctness relative to the statement; acceptance still needs expert
review of the 239-line statement and of the mathematics.
