# Audit: greedy online Steiner Forest is Θ(log k · log log k)-competitive (Gholami–Hajiaghayi–Hajiaghayi–Jabbarzade)

Status: **COMPLETE (2026-12-15 local / 12-16 UTC). Verdict: CONFIRMED as formally stated in Main.lean** (Lean kernel
`--fresh` + nanoda second kernel, standard axioms; term-level check that greedyCost uses the quantified tie rule).
Scope: (1) graph model with strictly positive costs on G's edges (metric model only partly, §3); (2) deterministic tie
rules that are functions of (G, c, purchased set, current pair); rules using request index, history or randomness are
not covered; (3) the match to the paper's Theorem 1 rests on an abstract/HTML excerpt only, and the paper's proof was
not read. See §7. Not related to P vs NP.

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
  * Graph model vs metric model (corrected after review, 2026-12-16): greedy on G is NOT the same as greedy on the
    shortest-path metric closure. Buying a closure edge uv does not make the G-edges on a u–v path free, so the two
    can differ. The upper bound implies the metric-model bound: apply it to the complete graph with metric costs.
    The Lean lower bound is for the graph model. It transfers to the metric closure only for a tie rule that prefers
    paths made of G-edges, not for every tie rule. Our reasoning, not Lean-checked.
  * Costs c on non-edges and on diagonal Sym2 elements are never summed (greedy and OPT use only G's edges).
- Source scan: no `axiom`, `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`,
  `ofReduceBool` in OnlineSteinerForest/ (grep; the only hits were the word "admits" in docstrings).
  Authors' AUDIT.txt (2026-10-29): build 3358 jobs, 2786 theorems audited, axioms propext/Classical.choice/Quot.sound.

## 4. Independent replay (run 49712894857, 2026-12-16 03:47–04:05 UTC, one job, 18 min, success)
Log read in full (job 153137470124, via `gh api .../actions/jobs/<id>/logs`):
Saved copy of the log: results/osf-replay-49712894857.log.
- Checked out 3849d0427d3599cd310be751401b9df1ae940f20; toolchain leanprover/lean4:v4.34.0. Workflow's own source
  scan: no `sorry` (word, incl. comments), no line starting with `axiom`, no `native_decide`/`implemented_by`/`extern`.
- `lake build OnlineSteinerForest.Main`: "Build completed successfully (3322 jobs)", 4 min 30 s, 3.4 GB RSS
  (Mathlib from its cache). Project oleans were not restored from any cache: the cache missed and the repo commits no
  `.lake`/`.olean` files. Prebuilt oleans would in any case be re-checked by `leanchecker --fresh` and nanoda.
  Built target: only the closure of Main.lean (3322 jobs; the authors' AUDIT.txt has 3358). Modules outside that closure
  (e.g. Graph/Nonnegative.lean, Greedy/ZeroOptimum.lean) were not built or checked.
- Build-time code: `lake build` runs untrusted code before the checker steps, so it could in principle tamper with the
  checker binaries. A grep of the project for #eval / run_cmd / run_elab / run_meta / initialize / IO. / elab / macro /
  syntax / set_option debug / skipKernelTC found only a standard `import Lean.Elab.Tactic.Omega` and the word
  "initialize" in a docstring (reviewer's scan, 2026-12-16). No elaboration-time IO, so negligible risk. Build-progress cache save failed (path pattern
  warning) — irrelevant to the result, but it means a re-dispatch rebuilds from scratch.
- Our collectAxioms: `upper_bound` and `lower_bound` both [propext, Classical.choice, Quot.sound]; no non-standard
  axioms.
- `#check` output of both theorems matches §2 (printed in the log). Note: in `lower_bound` the delaborator prints
  `∀ (selection : PathSelection), …` rather than an arrow `PathSelection → …`, which it does only when the body
  depends on `selection` — indirect evidence that greedyCost's instance is the bound variable (see §4b).
- Planted-false control (a theorem `False` added with kernel checking skipped, imported by NegImportA): plain
  leanchecker exit 0 (expected: it trusts imports), `leanchecker --fresh` exit 1 with the type-mismatch message
  (expected). So `--fresh` really re-checks imported declarations.
- `leanchecker --fresh AuditGeneric` (whole closure from the kernel up, incl. Mathlib and the project): exit 0,
  5 min 48 s, 3.4 GB.
- Second kernel: lean4export of the closure of both theorems (297 MB ndjson, sha256 13c7fdd0…0a4b), nanoda
  (ammkrn/nanoda_lib 7aa17cf) with permitted axioms [propext, Classical.choice, Quot.sound] and unpermitted
  axioms a hard error: "Checked 46966 declarations with no errors", exit 0. Control (NegA.bad) export: nanoda
  panics (assertion def_eq), exit 101, as expected.

## 4a. nanoda coverage rerun (run 50734639256, created 05:21:50 UTC, job log 05:22–05:37 UTC 2026-12-21, one job, success; added 2026-12-20 Pacific)
Context: after 2026-12-17 the AA audit showed that "nanoda passed" alone does not prove nanoda checked the audited
records, so the nanoda claim above was UNVERIFIED until this rerun. Same inputs as run 49712894857 (no extra_b64).
Log: results/osf-coverage-50734639256.log.
- Replay repeated: checked out 3849d04, 3322 jobs, both theorems [propext, Classical.choice, Quot.sound], --fresh control
  exit 1, `leanchecker --fresh AuditGeneric` exit 0 (5 min 29 s).
- Export **byte-identical** to the 2026-12-16 export (297,079,893 bytes, sha256 13c7fdd0…0a4b), 5,500,654 lines.
- Record-level coverage (tools/export_coverage.py): "RECORD OnlineSteinerForest.upper_bound: thm",
  "RECORD OnlineSteinerForest.lower_bound: thm", "RECORD coverage: OK"; 46,966 declaration records = nanoda's
  "Checked 46966 declarations with no errors" (exit 0).
- Targeted mutation (tools/mutate_export.py): first ordering refused as designed (donor after target); swapped:
  `lower_bound` (line 5,500,654) given `upper_bound`'s proof term (value 5163881 → 4921815), 1 line differing.
  nanoda (1 thread, RUST_BACKTRACE=1): panic at src/tc.rs:1006:71 "assertion failed: self.def_eq(u, v)", exit 101.
  Why this is the value-vs-type check (our reasoning, revised after review): the donor value is a closed term that
  nanoda already accepted as `upper_bound`'s proof in the main run, with the same (empty) levelParams (the tool
  requires equal levelParams), and every declaration it uses comes earlier in the file. So `infer(val)` should succeed
  (giving `upper_bound`'s type), and the failure is the comparison at tc.rs:92 (`assert_def_eq(inferred_type, ty)`;
  line 1006 is the body of assert_def_eq). The backtrace is weak support only: it was grep-filtered, and nanoda is
  built with LTO and no debug info, so inlined functions (possibly including `infer`) leave no frame. Its only
  `nanoda_lib` frame is `<nanoda_lib::util::ExportFile>::check_declar`.
  Ordering: with 1 thread nanoda checks declarations serially in its IndexMap order, which we assume is file order
  (parser insertion order, not verified in the source). The only changed record is `lower_bound`, the last line of the
  export, and every other record passed in the main run. So no later declaration could have unfolded the mutated proof.
- Scope: mutation-tested on `lower_bound` only; `upper_bound` is covered by the same code path (and by its record
  being present and counted), not by its own mutation. The headline-mutation step (auto donor, added this session)
  was not in this run. Shared inputs remain: both kernels read oleans built by the same `lake build`, and
  lean4export is trusted.
- Consequence: the "nanoda second kernel" claim for OSF is now **verified with record-level and mutation coverage**.

## 4b. Which tie rule does greedyCost use? (explicit-instance check)
There is a global instance `canonicalPathSelection` (priority 100, Graph/Paths.lean:45). Both Main.lean statements
bind `selection` and then `letI : PathSelection := selection` before `greedyCost`. In Lean 4 local instances are
tried before global ones, so the source should elaborate to `@greedyCost selection`; the upper_bound proof term
is the authors' lemma stated with explicit `@greedyCost selection`. The successful build therefore already settles
**upper_bound** at term level: had Main's statement picked the global instance, the defeq check against that lemma
would have failed. lower_bound's proof repeats the same `letI` form, so it needs the check below.
Decisive term-level check: audits/osf/explicit_instance_check.lean restates both theorems with explicit
`@greedyCost selection (Fin n) _ _ …` and proves them by `:= OnlineSteinerForest.lower_bound` / `upper_bound`
(a bound variable is not definitionally equal to the fixed canonical instance, so this would fail if the global
instance had been picked). Dispatched as audit-generic.yml run 49725448757 (extra_b64), est. 18 min, public repo
(minutes not billed). If the check passes, that settles the question. A failure would be inconclusive (e.g. a name
clash), not evidence of an error. Required log lines: "EXTRA STATEMENT CHECK ELABORATED", and `#print axioms` showing
only propext / Classical.choice / Quot.sound for both AuditOSF theorems. RESULT (run 49725448757, 05:19–05:38 UTC, success; log
results/osf-explicit-instance-49725448757.log): both AuditOSF theorems elaborated ("EXTRA STATEMENT CHECK
ELABORATED"). `#print axioms`: both [propext, Classical.choice, Quot.sound]. `leanchecker --fresh AuditGeneric`
(which includes the two AuditOSF theorems) exit 0. The same run repeated the replay: 3322 jobs, same axioms, controls
behaved as expected (--fresh control exit 1, nanoda control exit 101), nanoda "Checked 46966 declarations with no
errors". **So greedyCost in both statements is `@greedyCost selection`.**

## 7. Verdict
**Confirmed as formally stated** (two kernels, standard axioms, statements read and term-level instance check).
- Upper bound: ∃ C > 0 uniform over tie rules, greedyCost ≤ C·OPT·log(2k)·log log(4k) for every instance with k ≥ 1.
- Lower bound: ∃ c₀ > 0 such that for arbitrarily large k (some k ≥ max K 3 for each K) there is an instance with
  OPT > 0, fixed before the tie rule, on which every tie rule pays ≥ c₀·OPT·log k·log log k. Not "for every k".
  n is unbounded.
- Scope caveats: items (1)–(3) of the status line; k = list length (harmless, §3); Real.log arguments are > 1 where log
  log appears (k ≥ 3 gives log log 3 ≈ 0.094 > 0); nonnegative-cost / zero-OPT files not built or checked.
- What this does not establish: anything about the paper's informal proof or exposition.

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

Subagent pass 2026-12-16 (verdict review; it had not written the audit): no Critical/High. Medium: M1 §3 claimed
graph-greedy = metric-closure greedy (false; corrected, with the transfer that does hold); M2 "compiled by us" was an
inference (reworded); M3 build-time code-execution trust not recorded (it scanned: no elaboration-time IO; recorded).
Low: stale header; log citation; output filters hid nothing (checked); upper_bound already settled at term level by the
build; nanoda prints no types (export is from the same oleans); build target only Main's closure; delaborator and
local-instance reasoning correct to its knowledge. It confirmed explicit_instance_check.lean is set up correctly
(argument order, universes) and proposed the verdict wording and scope used in §7. All applied.
