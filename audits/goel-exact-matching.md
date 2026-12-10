# Audit: Goel, Exact Matching in deterministic time 2^{n^{o(1)}} from permanent lower bounds

Status: **IN PROGRESS** (statement read done; replay run 48441789876 still running)

## Source
- Repo: github.com/david44hello/paper_papadimitriou-yannakakis-1982-exact-matching
  @ b875af9b93be44424b19fa869f3c59ca400e9a3d, subdir `lean`, Lean 4.35.0
- Comparator config `comparator/comparator.json`: challenge `ExactMatching.Paper.Challenge`,
  solution `ExactMatching`, permitted axioms propext / Quot.sound / Classical.choice,
  35 theorem names. All 35 are in our replay.

## Step 1: what the informal claim is
Deterministic exact-matching (Papadimitriou–Yannakakis 1982) via derandomized PIT
for the Pfaffian, using a hardness-vs-randomness trade-off (Kabanets–Impagliazzo 2004)
from an arithmetic lower bound for the permanent. Main headline (Corollary 1): Exact Matching
in deterministic time 2^{n^{o(1)}}, using a superpolynomial permanent lower bound.

## Step 2: what is Lean-checked vs trusted
Proved without hypotheses (modulo replay):
- Lemma 2.1 (designs), Lemma 2.2 (reconstruction), Prop. 3.1 (division-free Pfaffian circuit
  via alternating clow sequences), Remark 2, the Ryser/threshold/embedding steps.
- `ki04_cor_7_4`: Kabanets–Impagliazzo Cor. 7.4 (root-finding circuit existence) is **proved**
  in the repo (`KI04Newton.ki04_cor_7_4_proved`, Newton iteration + Strassen homogenization),
  not assumed. Good: a cited result was turned into a checked one.
- Theorem 2(a)–(c) "decision witness" statements: conditional on `HypothesisH c μ₀`
  (an explicit hardness hypothesis for the permanent over ℚ), which is a theorem hypothesis,
  not an axiom.

Trusted (explicit hypotheses, marked UNREFEREED in the source):
- `A26_MainTheorem`: copied from "Claude (Anthropic), VP ≠ VNP over every field, preprint and
  Lean 4 formalization, Nov 23 2026, Theorem 1.1". Used only for Corollary 1
  (`cor_1_a26_implies_H`, `cor_1_implication`).
- `O26_Thm_1_1`: OpenAI, "Circuit lower bounds for Hamiltonian cycle and the permanent",
  Nov 24 2026, quantitative rate exp(c·(ln N)²/(ln ln N)²). The source itself notes that
  OpenAI's Lean files formalize only the qualitative statement, not this rate. Used only for
  Remark 1 (`rem_1_tradeoff`).

## Scope findings (from reading)
1. **The headline is conditional.** Corollary 1 is formalized as `A26_MainTheorem → ...`.
   The formal result is only as good as the A26 preprint.
   **Checked 2026-12-09:** Goel's copies of `Computes`, `perm`, `hc`, `Beyond` and the body of
   `A26_MainTheorem` are textually identical to `vp-vnp/Statement.lean` in anthropics/formal-math
   @ 6bb031d7 (script comparison of definition text). Goel instantiates it at universe 0
   (`A26_MainTheorem.{0}`), which is implied by the original universe-polymorphic statement, so
   using it as a hypothesis is sound. The VP ≠ VNP artifact itself has already been replayed by
   outside checkers (ideas/03), so we do not re-audit it here.
2. **Running time is not formalized.** What is checked is correctness of the PIT tests and
   explicit bounds on the number of evaluation points (e.g. ≤ exp₂(exp₂(K·(log₂ s)^{3/4}))).
   The step "this many evaluations ⇒ a deterministic TM running in 2^{n^{o(1)}} time" is
   informal. That step is routine, but it is a gap between the Lean and the headline.
3. Remark 1 relies on a quantitative rate that the cited source has not formalized.

## Step 4: replay (pending)
Run 48441789876 (`audit-generic.yml`): collectAxioms for all 35, `leanchecker --fresh` with
planted-false controls, lean4export + nanoda with control.

## Follow-up candidate surfaced by this audit
- A26 = a claimed Lean-formalized proof of VP ≠ VNP over every field (Valiant's conjecture),
  Nov 23 2026. That would be a far larger claim than anything audited so far. Added to NEXT.md
  as a high-priority audit target: find the artifact, check the statement of
  `Statement.MainTheorem` (definitions of `Computes`, `Beyond`, `hc`, `perm`), and replay.

## Verdict
Pending.
