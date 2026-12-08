# Audit: exact circuit size of the edge function on forests (Brilliant / OpenGoat P vs NP project)

**Claim:** for a forest G with at least one edge, the edge function
f_G(x) = OR over edges uv of (x_u AND x_v) has minimum circuit size exactly |E| + τ(G) − 1,
in the model: fan-in-two AND, OR, NOT gates, every gate counted (NOT included), inputs free.
Also: cycle C_n (n ≥ 5) minimum n + ⌈n/2⌉ − 1; 4-cycle minimum 3.
**Source:** note https://pequalnp.com/papers/note-1 (24 Nov 2026); Lean statements L104 (forest
lower bound), L105 (upper bound for any graph from any vertex cover), L106 (cycles), L112 (C4) in
github.com/open-goat/pequalnp-proofs, audited at commit 4db4bf9 (6 Dec 2026), Lean v4.36.0,
Mathlib fc4f59e. Tracker: no human mathematical review; prior-work status unclear.
**Status: audit complete (2026-12-07). Verdict: CONFIRMED as formally stated — by independent Lean
kernel replay AND by an independent SAT computation on all forests up to 7 vertices. Prior-work status
of the lower bound unknown. Not peer review; no bearing on P vs NP.**

## 1. Statement faithfulness (DONE, by reading the definitions)
- `HasCircuitSize n f s` (Defs/MetaComplexity.lean): ∃ circuit with `FanInTwo`, `size ≤ s`, computing
  f on every input. `FanInTwo`: every gate is AND/OR/NOT with ≤ 2 input wires. `size` = number of
  gates (Defs/CircuitLowerBounds.lean), so NOT and constant gates count; inputs free. ✓
- Gate semantics: AND = all, OR = any, NOT = negation of first input; 0-input AND/OR (and 0-input
  NOT = true) are constants; repeated inputs allowed. Output may be any wire. A gate reading a
  wire index that does not exist yet (including later wires or itself) reads `false` — so acyclicity
  holds, and out-of-range indices act as a free constant 0. Otherwise a fan-in-2 De Morgan-style
  model with negations counted as gates. Unused gates count toward size (only weakens upper bounds). ✓
- L104: ∀ forest G with an edge, ∀ k ≤ every vertex cover's size, HasCircuitSize … s →
  |E| + k ≤ s + 1. With k = τ(G): s ≥ |E| + τ − 1. Function is exactly f_G (decide ∃ i j, Adj i j ∧
  x i ∧ x j); `edgeFinset.card` = |E| for a SimpleGraph. ✓
- L105: ∀ G with an edge, ∀ vertex cover T: HasCircuitSize … (|E| + |T| − 1). ✓ L104 + L105 with
  T a minimum cover give the exact value for forests.
- L106 (n ≥ 5, edges i ~ i+1 mod n): HasCircuitSize s ↔ n + ⌈n/2⌉ ≤ s + 1. ✓ L112: C4 ↔ s ≥ 3. ✓
- Source scan: 0 `sorry` in MetaComplexity; the only "axiom" matches in the repo are words in
  comments, not declarations.

## 2. Independent computational check (DONE) — does not use Lean
`edge_function_check.py`: exact minimum circuit size by SAT (CaDiCaL), same gate model
restricted to AND2/OR2/NOT (constants and copies never shrink a minimum circuit for a
non-constant function). Minimum g has a SAT witness, re-simulated on all 2^n inputs, and an
UNSAT result for g − 1 (relative to our encoding). Results (`results/edge_function_forests.csv`):
- **All 72 non-isomorphic forests with 2–7 vertices and ≥ 1 edge: SAT minimum = |E| + τ − 1. 0 mismatches.**
- Cycles: C4 = 3, C5 = 7, C6 = 8, all as claimed. C7 timed out (not checked).
Our SAT circuits are valid in their (larger) model, so they confirm the upper bound directly. For the
lower bound: constants (incl. the free `false`), copies and repeated inputs can always be removed
without adding gates for a non-constant, non-literal function, and trimming to the output cone is
safe; the adversarial reviewer confirmed by brute force in the full Lean-like model (free false,
0/1/2-input gates, repeats, any output wire) that P4, P5, 2K2, star K1,3 and C4 have no smaller
circuits than claimed. Every size below the minimum is UNSAT (not only g − 1). Caveat: UNSAT results
are not certified with DRAT proofs; they are relative to our encoding.

## 3. Prior work (partial)
- The upper-bound construction (OR over a vertex cover T of x_t AND (OR of its assigned neighbours))
  matches the vertex-cover representation of quadratic functions that appears in Jukna's Boolean
  Function Complexity drafts (exact chapter/theorem not pinned down) — likely folklore; not verified.
- Exact lower bound for forests: one web search on 2026-12-07 (query: circuit complexity graph
  function "vertex cover" quadratic monotone Boolean function exact gates edges forest) found
  Alon–Boppana (monotone), Jukna (single-level conjecture, quadratic functions), Jukna's book drafts,
  and the project's own note; none states this exact bound. Undetermined — needs an expert in
  gate elimination / graph complexity.

## 4. Remaining
- **Lean rebuild + replay: PASSED** (Actions run 47965009431, Lean 4.36.0, Mathlib fc4f59e, commit
  4db4bf9): our own `collectAxioms` on L104, L105, L106, L112 → only [propext, Classical.choice,
  Quot.sound]; planted-false-theorem control on 4.36.0: plain leanchecker exit 0, `--fresh` exit 1
  (works as validated earlier on 4.34.1/4.35.0); `leanchecker --fresh` on each statement's audit
  module: exit 0, ~7 min each. 0 `sorry`; the 5 regex hits for "axiom" are doc-comment lines.
- Minor hygiene finding: the four statement modules cannot be imported into one file — helper lemmas
  share names (`getD_ofFn` in Helpers/CoverCircuitList.lean and Helpers/LgpB/OrChain.lean; also
  `getD_ofFn_ext` twice). Harmless for correctness (each statement checks on its own).
- Earlier attempts: Actions job `audit-edge-function-replay.yml` (started 2026-12-08 01:15 UTC = 2026-12-07 17:15 Pacific; first run failed on a grep-exit-code
  bug in the script (0 matches = failure under pipefail), fixed and rerun).
- Adversarial review: DONE (subagent). No substantive flaw; 3 precision fixes applied (free `false`
  constant, uncertified UNSAT, prior-work citation softened and search recorded). Forest counts
  per n confirmed against the known sequence (1,2,5,9,19,36 for n = 2..7).
- Significance (for any summary): linear-size bounds for a function in P on very structured
  inputs; no bearing on P ≠ NP. Value is as an exact-complexity result, if new.
