# Audit (triage): Nag, near-cubic wire lower bounds for SYM∘THR / THR∘THR (ECCC TR26-167)

Status: **TRIAGE COMPLETE 2026-12-12 — no verdict on the mathematics; Lean replay infeasible for us.**
Scope of this session: reading only (paper source + Lean statement files from the author's repository), two
numeric sanity checks of assumed hypotheses, adversarial review. Nothing was built; no CI minutes used.

## Sources actually read
- github.com/devnag/near-cubic-wires, cloned at commit `a17f32b` ("Version 3: short PCP in the Murray–Williams
  form…"), 2026-12-12. Read: `README.md`, `Challenge.lean`, `Check.lean`, `comparator.json`, `lakefile.toml`,
  `Makefile`, `Statement.lean` (circuit model, E^NP model, Theorem 2.5, HLW06, RS62, CLW20 Thm 1.13 bindings),
  `SourceMapping/7-refuter.md` (first 80 lines), `paper/paper_v3.tex` (abstract, §1.1, §1.2 relation to CTW,
  §1.3 comparison).
- The ECCC page was read on 2026-12-13 (see §6b).

## 1. Exact statements
Paper v3 headline (Theorem "main, compact form"; paper_v3.tex lines 167–176): for every fixed c > 0 there is
F_c ∈ E^NP and b_S, b_T > 0 such that for all sufficiently large n, no SYM∘THR circuit with ≤ b_S n³/log¹⁰ n
wires and no THR∘THR circuit with ≤ b_T n³/log¹² n wires has agreement ≥ 1/2 + n^{-c} with (F_c)_n. Real weights;
no separate bound on gate count or fan-in. Separately, at fixed advantage: log⁵ n and log⁹ n.

**What the Lean artifact states (`NearCubicWires.Paper.theorem_2_5`, Statement.lean l.1727)** — only the
**fixed-advantage** version (paper Thm 2.5 / "main-fixed"), *not* the inverse-polynomial headline:
∀ γ ∈ (0, 1/2), ∃ language, ∃ b_S, b_T > 0, language ∈ E^NP (see model below), and for all n ≥ onset:
every SYM∘THR circuit with agreement ≥ 1/2+γ has Σ_i (|supp g_i| + 1) > b_S n³/⌈log₂(n+2)⌉⁵, and every THR∘THR
circuit with agreement ≥ 1/2+γ has Σ_{i: top weight ≠ 0} (|supp g_i| + 1) > b_T n³/⌈log₂(n+2)⌉⁹.

**It is conditional.** The proved theorem is `theorem_2_5_from_literature : H1 → … → H9 → theorem_2_5`, with
nine published results assumed as hypotheses (README table): CTW26 Lemma 3.2; CW19 Prop. 18(2); Williams 2014
Cor. 4.4; HLW06 Thm 8.2 (Gabber–Galil expander); Rosser–Schoenfeld 1962 (3.14); Murray–Williams 2020 short PCP;
CLW20 Lemma 3.11 (with a documented fix: false as printed at n = 1); CLW20 Thm 1.13 (refuter with NP oracle,
labelled *Informal* in CLW20, read for multitape machines); CLW20 Lemma 3.9 (STV amplifier). The author's README
says four of the nine (6–9) "need a correction or a derivation beyond the printed sentence".
CLW20 Lemma 3.8 (XOR lemma) is proved in Lean, not assumed.

## 2. Checked vs trusted (as claimed by the repo; we have not replayed)
- Claimed Lean-checked: the whole new part (wire-touch restriction, residualization, batch evaluation,
  AND₄-CAPP algorithm, componentwise transfer, XOR lemma, length schedule) ⇒ Theorem 2.5, from H1–H9.
- Trusted: H1–H9 are true *as formalized* (a false hypothesis makes the theorem vacuous); `Statement.lean`
  definitions match the paper; Mathlib; the kernel.
- Our scan of the 8,565 `.lean` files (931,949 lines): `sorry` appears only in `Challenge.lean` (the intentional
  statement placeholder for comparator: `NearCubicWires.theorem_2_5_from_literature`, permitted axioms propext,
  Quot.sound, Classical.choice per comparator.json; `Check.lean` does not import it) and in a comment of
  `Check.lean` mentioning `sorryAx`; no `axiom` declarations, no `native_decide`, `implemented_by`,
  `@[extern]`, `unsafe`, `csimp`, `ofReduceBool`, `debug.skipKernelTC`; `opaque` occurs only in comments.
  This is a text grep, not a substitute for `#print axioms` on a build.

## 3. Lean replay: not feasible under our resources
README: `make` needs ~66 GB disk and **≥ 96 GB RAM** (one module ~41 GB; peak ~82 GB); 2 h 36 min on 90 cores.
Comparator run: 5 h 48 min, 59 GB peak for the comparator process, 131 GB for the whole sandbox. nanoda was not
run on this version; on the repo's first release it needed > 150 GB and did not complete (author ships
`enable_nanoda: false`). Free GitHub-hosted Linux runners are far below this (our VP≠VNP replay
already failed on disk/memory at a much smaller size). Under the money rule (no paid runners) **we cannot replay
this artifact at all**, not even after the monthly reset. Recorded so no session queues it.

## 4. Definitions vs informal claim (read, not machine-checked)
- THR gate: real weights, real threshold, `eval = [θ ≤ Σ wᵢ xᵢ]`; support = {i : wᵢ ≠ 0} (enforced by a field).
  SYM∘THR: top is an arbitrary `ℕ → Bool` of the number of true bottom gates. THR∘THR: real top weights.
  Matches "arbitrary real weights".
- Wires: SYM∘THR counts |supp| + 1 per bottom gate (input wires + one wire to the top); THR∘THR skips bottom
  gates with top weight 0. Matches the paper's W(C) as far as read; inputs are 0/1 (`bitAsReal`).
- Agreement: fraction of all 2ⁿ inputs, real division, `1/2 + γ ≤ …`. Fine.
- E^NP: one fixed multitape oracle program (binary tapes, framed input/output) halting within 2^{e·max(1,n)}
  steps for every n and input; oracle query cost = query length + 1; the oracle is any `ℕ → Bool` with an
  `EncodedNPVerifier` (iff, polynomial witness length and polynomial verifier time in the code's bit length).
  This looks like a faithful E^NP. (Register-machine `NPOracleProgram` with bounded bit widths exists in the file
  but is not what Theorem 2.5 uses.)
- `StatementChecks/` skimmed only: `Theorem2_5_Nontrivial.lean` l.51 `constant_language_fails` (a constant
  language is beaten by a zero-wire circuit, so the conclusion has teeth); `Theorem2_5_PreparedCircuits.lean`
  relates W(C) to the paper's "prepared" presentations. Proofs not read. Hypotheses H1–H3, H6, H7, H9 not read.

## 5. Attacks on trusted steps
- **H4 (HLW06 Thm 8.2, as formalized)**: computed λ(G_n) = max(|λ₂|, |λ_min|) of the 8-regular Gabber–Galil
  multigraph exactly as defined in Statement.lean (`python3 audits/nag-scripts/check_hlw_rs.py 45 2000000`,
  floating point) for n = 2..45: maximum 6.388 (at n = 45, still rising with n) < 5√2 ≈ 7.071. No counterexample
  for these small n only.
- **H5 (RS62 (3.14), as formalized, natural log)**: checked x(1 − 1/(2 ln x)) < θ(x) at x = 563 and at the left
  limit of every prime up to 2·10⁶: minimum margin ≈ 0.62 (just below p = 569). No counterexample.
- Both are well-known theorems; these checks only test the *transcription* (log base, indexing, n = 1 edge case
  is excluded by `2 ≤ |V|`). They are evidence, not certificates.
- **H8 (CLW20 Thm 1.13)** is the riskiest: CLW20 labels it *Informal*; the binding (Statement.lean l.2314)
  makes it a formal statement in the author's own multitape model: for every T that is `TimeConstructible` and
  `InClockRange` (n ≤ T(n) ≤ 2^{C(n+1)^k}; l.2268–2276) there are L ∈ NTIME[T] and one oracle program R with a
  degree d such that for every o(T)-time nondeterministic machine M guessing ⌊n/16⌋ bits (l.1390; the printed
  theorem says n/10, so this reading is weaker/safer), with C and onset depending on M (l.2297), R with oracle
  `RecoveryOracle.sourceSAT` (3-CNF SAT in a specific encoding; l.2301) outputs within C·(T(n)+1)^d steps an x with
  M(x) ≠ L(x). The author says it "follows from the
  proof of CLW20 Theorem 4.6 run for them". Whether this formal reading is true is a mathematical question we
  did not settle. A false hypothesis would make the Lean theorem vacuous.
- The author has already found two printed source statements false or over-promising (CLW20 Lemma 3.11 at n = 1;
  CLW20 Lemma 3.10 short PCP, replaced in v3). That raises, not lowers, the need to check H6–H9 independently.

## 6. Novelty relative to Chen–Tal–Wang (TR26-039) — from the paper's own text
The paper (§1.2–1.3) says the architecture is CTW's (random restriction → counting polynomials → batch evaluation
→ algorithmic method) and that the change is the resource charged (wires, support-aware survival) plus exact
residualization, deterministic selection, AND₄ transfer and the almost-everywhere correlation form. It states the
bounds are incomparable with CTW (gate consequence only ~n²/polylog, at the scale of Tamaki 2016), and compares
with Kane–Williams (n^{5/2}/polylog wires, explicit linear-time function). So the paper does not claim a better
gate bound; Goldreich's doubt (as recorded earlier) is about how much is new, which the paper partly concedes.
Whether the wire-touching analysis is correct is the real question, and the Lean artifact would answer it only
modulo H1–H9 and only if it builds.

## 6b. ECCC page (read 2026-12-13, stored copy of that date)
- TR26-167 submitted 6 Sep 2026; Revision #1 accepted 25 Sep 2026 (rewritten for readability, credits
  Chen–Tal–Wang, links the Lean repo).
- Comment #1, Oded Goldreich, 9 Sep 2026 ("Concerns about this TR"), paraphrased: readers raised two concerns
  he finds correct — the text seems entirely LLM-generated and is very hard to read (ECCC will not allow this in
  future); and the core result seems to reinterpret Chen–Tal–Wang (random restriction + CAPP algorithm for
  Williams's approach) counting wires instead of gates, without saying so in the abstract/intro.
- Comment #2, Dev Nag, 27 Sep 2026: accepts both points; v2 (Zenodo, 15 Sep) credits CTW in abstract/intro and
  adds §1.2; announces the Lean proof; announces a companion paper claiming n^{7/2}/polylog wires (and
  n^{5/2}/polylog gates) for E^NP, Lean "in progress". Not examined by us.
- Our reading of v3 §1.2 agrees: the paper now concedes the architecture is CTW's.

## 7. Literature / prior audits
Two web searches (2026-12-12) found only the ECCC page and related papers (CTW TR26-039, Chen arXiv:1805.10698,
Kane–Williams arXiv:1511.07860); no independent replay or review of devnag/near-cubic-wires in the snippets
(search is not exhaustive).

## Adversarial review (separate subagent, 2026-12-12)
No Critical. Confirmed the Theorem 2.5 summary, fixed-advantage-only scope, script correctness (maps, eigenvalue
order, θ boundary logic; re-ran with the same numbers), and found no way the E^NP/oracle or circuit model makes
the theorem easier. Fixed: High — H8 binding restated exactly (clock range, n/16, M-dependent constants, specific
SAT oracle); Medium — nanoda/sandbox memory facts corrected, verdict hedged; Low — exact command recorded, small-n
caveat, `sorry` hits named.

## Triage verdict
**Not auditable by us end-to-end.** Formal content: a conditional theorem (nine assumed published results ⇒
fixed-advantage version), with a large (~0.93 M lines) proof we cannot rebuild. Definitions of the circuit
model, wire count, agreement and E^NP read as faithful by hand (not machine-checked; StatementChecks only
skimmed). Two of nine hypotheses pass numeric transcription
checks. Open: H8 (informal source, re-derived), H6/H7/H9 (documented corrections). Even if fully correct, this is
a depth-two threshold-circuit wire bound for E^NP — no bearing on P vs NP.

Possible follow-up (local reading only, if Sebo wants it): compare the H8 binding against CLW20 Theorem 4.6's
formal statement; read `StatementChecks/`. Low priority.
