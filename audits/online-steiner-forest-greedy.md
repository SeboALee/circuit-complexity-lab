# Audit: greedy online Steiner Forest is Θ(log k · log log k)-competitive (Gholami–Hajiaghayi–Hajiaghayi–Jabbarzade)

Status: **IN PROGRESS (2026-12-15 local / 12-16 UTC)** — statement check done by hand and reviewed (§6); independent replay
(GitHub Actions run 49712894857) dispatched, result not yet recorded. No verdict yet. Not related to P vs NP.

## 1. Claim
- Paper: "The Tight Competitive Ratio of Greedy for Online Steiner Forest", arXiv:2610.40569 (v1, 29 Oct 2026),
  unrefereed. Abstract/HTML excerpt read via search: O(log k log log k) upper bound for arbitrary instances,
  matching Ω lower bound; refutes the O(log k) conjecture of Awerbuch–Azar–Bartal (whose bound was O(log² k)).
  Theorem 1 (upper bound) in the HTML excerpt: greedy ≤ C* · OPT · log(2k) · log log(4k).
- AI involvement (kingy.ai tracker record `cs-online-steiner-forest-greedy-tight-ratio-2026`, page modified
  2026-12-11): GPT Astra and Gemini Argon assisted; authors accept responsibility. Tracker: "formal repository
  reports standard-axiom checking but was not rebuilt or semantically certified by Kingy"; "no completed
  independent correctness assessment was located".
- Lean artifact: github.com/igholami/online-steiner-forest-lean at 3849d0427d3599cd310be751401b9df1ae940f20
  (the commit the tracker pins). Lean v4.34.0, Mathlib v4.34.0, 525 modules, 25,177 lines.

## 2. Exact formal statements (OnlineSteinerForest/Main.lean, read in full)
- `upper_bound`: ∃ C > 0, ∀ tie rule `selection : PathSelection`, ∀ n, G : SimpleGraph (Fin n),
  c : Sym2 (Fin n) → ℝ positive on G's edges, requests : List (Fin n × Fin n) all reachable in G, length ≥ 1:
  greedyCost ≤ C · optimum · log(2k) · log(log(4k)), k = requests.length.
- `lower_bound`: ∃ c₀ > 0, ∀ K, ∃ instance (positive costs, k ≥ max K 3, optimum > 0) such that ∀ tie rule:
  c₀ · optimum · log k · log(log k) ≤ greedyCost.
**Scope: strictly positive edge costs only** (both theorems assume c > 0 on edges; files Graph/Nonnegative.lean
and Greedy/ZeroOptimum.lean exist but Main.lean states no c ≥ 0 version — not checked whether one is proved).
The match between these Lean statements and the paper's own theorems rests on a search excerpt of the arXiv HTML,
not a reading of the paper — unverified.
Quantifier order is the strong one in both: C is uniform over tie rules; the lower-bound instance is fixed before
the tie rule (so no adversarial tie-breaking is needed).

## 3. Definitions checked by hand (Graph/Cost, Paths, Feasibility, Optimum; Greedy/Algorithm)
- `edgeCost c F` = Σ_{e∈F} c e; `residualCost c B F` = Σ_{e∈F\B} c e (purchased edges free).
- `PathSelection.choose` returns the edge set of a simple G-path s→t minimizing residual cost among *all* simple
  s–t paths (spec field); the theorems cover every *deterministic* tie rule that depends only on (G, c, purchased set, current pair);
  rules using the request index, history or randomness are not covered. The class is inhabited
  (`canonicalPathSelection`, fully proved), so ∀ selection is not vacuous. Lower-bound instances are built under
  the canonical rule and then proved for every rule (harmless for the statement).
- `greedy`: processes requests in list order from ∅, each step B ∪ (chosen path). `greedyCost` = edgeCost of the
  final purchased set (= sum of incremental payments, lemma `greedyStep_cost`).
- `optimum` = min edgeCost over all edge sets F ⊆ E(G) whose induced graph connects every requested pair (a genuine
  minimization over the finite powerset; cycles allowed, harmless with positive costs).
- Faithfulness notes (our reasoning, reviewed below):
  * Minimizing over simple paths rather than walks loses nothing: residual costs are ≥ 0, so any walk can be
    shortcut to a simple path of no larger residual cost.
  * k is the list length, counting duplicate and s = t requests. This does not weaken the upper bound: with positive
    costs an already-connected pair has a residual-0 path, any chosen path then has residual 0, so it adds no edge;
    greedy on the deduplicated list buys the same set and OPT is unchanged, so the theorem applied to the
    deduplicated list gives the bound with k = number of distinct non-trivial pairs (log factors monotone in k).
    For the lower bound, extra requests only enlarge the right-hand side, so padding cannot help the authors.
  * Real.log of a negative number is not an issue: arguments are ≥ log 3 > 1 where log log appears.
  * Graph model vs metric model: greedy on a graph equals greedy on its shortest-path metric closure (standard;
    not separately checked).
  * Costs c on non-edges and on diagonal Sym2 elements are never summed (greedy and OPT use only G's edges).
- Source scan: no `axiom`, `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`,
  `ofReduceBool` in OnlineSteinerForest/ (grep; the only hits were the word "admits" in docstrings).
  Authors' AUDIT.txt (2026-10-29): build 3358 jobs, 2786 theorems audited, axioms propext/Classical.choice/Quot.sound.

## 4. Independent replay (pending)
audit-generic.yml run 49712894857 (dispatched 2026-12-16 03:47 UTC by the GitHub clock): fresh `lake build
OnlineSteinerForest.Main`, our own collectAxioms on both theorems, planted-false control, `leanchecker --fresh`,
nanoda second kernel. Estimated 1–2 h on one runner; repo is public, so standard-runner minutes are not billed.
Comparator (`lake comparator`) not used: it needs Lean ≥ 4.35.0, this project is 4.34.0.
Also requested: `#check @lower_bound` with `pp.explicit` to confirm the greedyCost instance argument is the bound
`selection` (upper_bound is cross-checked by its explicit `@greedyCost selection` proof term; lower_bound is not).
Next session: read the log and record here, then verdict + adversarial review of the verdict.

## 5. What a replay will NOT establish
The paper's proof is not read by us; the Lean proof is what would be checked. Correctness of the formal theorem
says nothing about the paper's informal exposition. No claim about optimal online algorithms (Berman–Coulston
O(log k) is a different algorithm).

## 6. Adversarial review (rule 5)
Subagent pass 2026-12-15: no Critical/High. It confirmed by reading the sources: letI instance genuinely used in
upper_bound; class inhabited; dedup and walk-shortcut arguments correct; online model faithful; own source grep
clean. Medium: positive-cost-only scope unstated; "every tie-breaking" overclaimed. Low: lower_bound instance not
cross-checked; canonical-rule construction; graph vs metric; status/date wording; paper statement only from an
excerpt. All fixed above.
