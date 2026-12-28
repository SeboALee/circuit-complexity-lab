# Audit: Goel, Exact Matching in deterministic time 2^{n^{o(1)}} from permanent lower bounds

Status: **CONFIRMED AS FORMALLY STATED, CONDITIONAL HEADLINE** (2026-12-10 UTC)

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

## Step 4: replay (run 48441789876, `audit-generic.yml`, ubuntu-latest, 2 cores)
- `lake build ExactMatching`: 2,745 jobs, 3 min 24 s (Mathlib cache), no errors.
- Statements of all 35 Comparator theorems elaborated (`#check`) against the build.
- Controls: `leanchecker NegImportA` exit 0 (plain mode does not see the planted theorem one
  import away, as expected); `leanchecker --fresh NegImportA` exit 1 (rejects it). Control OK.
- **`leanchecker --fresh AuditGeneric`** (full transitive closure of all 35 theorems, Lean
  4.35.0 kernel): exit 0, 4 min 56 s.
- **nanoda** (second, independent kernel, Rust, @7aa17cf6) on the lean4export of the 35
  theorems: "Checked 46287 declarations with no errors", exit 0, with
  `unpermitted_axiom_hard_error: true` and permitted axioms propext / Classical.choice /
  Quot.sound only. So no `sorryAx` and no project axioms anywhere in the closure.
  Control export: panicked `assertion failed: self.def_eq(u, v)`, exit 101, as expected.
- Tooling gap found and fixed: our workflow printed the per-theorem `AXIOMS` lines through
  `tail -80`, and the long `#check` output pushed them out of the log. The axiom guarantee above
  comes from nanoda's hard error instead. Workflow fixed (axiom lines now printed first and
  filtered for non-standard axioms) for future runs.

## Step 4b: `lake comparator --paranoid` (run 48450794251, audit-comparator.yml, 2026-12-10)
Following the author's README: challenge `comparator/ExactMatching/Paper/Challenge.lean` and
`comparator/comparator.json` copied into the Lean project, then
`lake --no-cache comparator --config=comparator.json --paranoid` (Lean 4.35.0, bubblewrap sandbox).
- All 35 theorems: solution states exactly the challenge statements, only standard axioms.
- Accepted by **six kernels**: Lean paranoid, lean4lean, nanoda, con-leche (44,479 declarations,
  --verified), con-ron (44,479), Lean default. "Your solution is okay!", 10 min 9 s.
- This closes the statement-match step at the term level (beyond our reading of the files).

## Step 4c: nanoda coverage rerun (run 52062589218, audit-generic.yml, 2026-12-27 UTC)
Same inputs as run 48441789876 (repo, commit b875af9b, subdir `lean`, the 35 theorems; no extra, no skip_fresh);
workflow now includes record-level coverage, targeted mutation controls and the GATE block. Success, 12 min 11 s
(API job metadata 05:25:43–05:37:54 UTC; the log's last line is 05:37:51). Log: `results/goel-cov-52062589218.log`.
- Build 2,745 jobs OK; all 35 `AXIOMS` lines `[propext, Classical.choice, Quot.sound]`, non-standard list empty;
  source grep for `sorry` / `axiom` / `native_decide|implemented_by|extern` empty.
- Controls: `leanchecker NegImportA` exit 0, `--fresh NegImportA` exit 1 (as expected).
  `leanchecker --fresh AuditGeneric` exit 0 again (4 min 12 s; not skipped).
- Export SHA-256 `8bfc62b7…cde7063` (344,575,598 bytes): **byte-identical** to the first run 48441789876
  (its log, re-read this session, prints the same hash).
- COVER: all 35 names ≥ 1; RECORD: all 35 are `thm` records, "RECORD coverage: OK"; 46,287 declaration records
  = nanoda main "Checked 46287 declarations with no errors". NegA rejected (tc.rs:1006 def_eq, exit 101).
- `mut` (optional): first attempt refused by the tool (donor after target), retried swapped: `cor_1_implication`
  (line 4,644,464) given `cor_1_a26_implies_H`'s proof term → rejected at tc.rs:1006 def_eq. Full file only (no truncation), so not attributed to the target by itself.
- **Headline controls** on `cor_1_a26_implies_H` (line 1,387,801 of 6,471,862; auto donor
  `ExactMatching.Beyond._proof_1`, line 1,385,658, different type id): prefix_check OK (32,478 const refs scanned
  before the target, 0 refer to it); `maint` (unmutated prefix up to and including the target) passed,
  17,705 = PREFIX_DECLS; `mutt` (same prefix, target value swapped; GATE diff: only line 1,387,801 differs)
  rejected at tc.rs:1006 def_eq, exit 101; `muta` (full file) rejected likewise. The panic message is
  `assertion failed: self.def_eq(u, v)` inside `check_declar`. (The filtered backtrace shows no infer frame, but a
  release build inlines frames, so that alone proves little.) Argument for attribution: the donor `_proof_1` lies in
  the prefix and passes in `maint`, and every record before the target is identical in both files, so the only new
  check in `mutt` is the swapped value against the target's declared type. That tc.rs:1006 is that check is from
  earlier reading of nanoda's source (LOG 2026-12-19), not from this log. GATE: six OK/REJECTED lines, no
  "GATE: FAILED", job succeeded. Gap (reviewer Low): GATE diff checks that one line differs, not that only its
  `value` field changed (mutate_export.py rewrites the line with json.dumps).
- What this adds: nanoda rejects a wrong proof term substituted into the headline record `cor_1_a26_implies_H`,
  so that record's value is checked, not just parsed. The target sits early in the export (prefix 17,705 of 46,287 records),
  so `maint` covers only that prefix; the 28,582 later records are checked by nanoda main (pass). None of the
  46,286 non-headline records has its own mutation control, as in every earlier audit. The headline is still the *conditional*
  `A26_MainTheorem → ∃ c μ₀, HypothesisH c μ₀`; this run says nothing new about A26 itself
  (see audits/openai-vp-vnp.md for that artifact).

## Follow-up candidate surfaced by this audit
- A26 = a claimed Lean-formalized proof of VP ≠ VNP over every field (Valiant's conjecture),
  Nov 23 2026. That would be a far larger claim than anything audited so far. Added to NEXT.md
  as a high-priority audit target: find the artifact, check the statement of
  `Statement.MainTheorem` (definitions of `Computes`, `Beyond`, `hc`, `perm`), and replay.

## Verdict
**Confirmed as formally stated**: our own Lean --fresh and nanoda runs (with controls), and Lean's
`lake comparator --paranoid` (term-level statement match against the author's challenge, six kernels).
2026-12-27: nanoda coverage rerun (Step 4c) — export byte-identical, record coverage OK, headline mutation
control (mutt/maint) rejected/passed as required. Verdict unchanged; nanoda's check of the headline record is now
covered by a mutation control. The mathematics stays a candidate for expert review.
What that means in plain words:
- Unconditional and checked: the PIT test is correct and the number of evaluation points obeys
  the stated explicit bounds, **given** the permanent-hardness hypothesis `HypothesisH`;
  Kabanets–Impagliazzo Cor. 7.4 and the Pfaffian circuit construction are proved, not assumed.
- Conditional: the headline (Corollary 1, Exact Matching in deterministic 2^{n^{o(1)}} time)
  is checked only as `A26_MainTheorem → …`, where A26 is Anthropic's unrefereed VP ≠ VNP claim.
  The copy of A26's statement is textually identical to the source. Remark 1 depends on an
  OpenAI rate that the source itself has not formalized.
- Not formalized: the translation from "this many evaluation points" to a TM running-time bound.
No errors found.
