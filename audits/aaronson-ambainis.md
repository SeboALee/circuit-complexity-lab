# Audit: Lean formalization of a proof of the Aaronson–Ambainis conjecture (Turturean / PSI)

Status: **Verdict: CONFIRMED as formally stated by the Lean kernel (`leanchecker --fresh`), standard axioms,
term-level statement check against the arXiv wording. Second kernel: nanoda checked the export without errors
(46,962 declarations); all four theorems are `thm` records in that export (run 50232077780); and a targeted mutation
control (run 50451762586, 2026-12-19 UTC) shows nanoda rejects, in its type checker (`assertion failed:
self.def_eq(u, v)`, src/tc.rs), the same export with only `aaronson_ambainis_explicit`'s proof term swapped (§5a).
So nanoda is a second kernel with SHARED inputs (mutation-tested on `_explicit`; the other three theorems by the shared code path, src/tc.rs:88-92) (same elaborated declarations via lean4export,
which is trusted); the mutation was applied to `_explicit`, not to the headline `aaronson_ambainis` (see §5a caveats).**
See §6 for scope. Not related to P vs NP directly (quantum vs classical query complexity).

## 1. Claim
- Paper: D. Turturean (PSI), "A proof of the Aaronson–Ambainis conjecture", arXiv:2611.09773 (title/abstract seen in
  search results only; we read the repo's README and Lean sources, not the paper). AI-produced per the repo's own
  disclosure ("The proof, the paper and the formalization were produced by AI models").
- Lean artifact: github.com/physical-superintelligence/aaronson-ambainis at
  2a6ceaef872ae993708950f951989134084b851a (single commit "Initial commit"). Lean v4.33.0, Mathlib v4.33.0
  (manifest rev db584cd6…), 85 .lean files under AaronsonAmbainis/.
- Expert engagement already exists (search snippets, 2026-12-17; not read in full): an exposition, arXiv:2611.11626
  (also guyblanc.github.io/AA_Exposition.pdf), and "A short proof of the Aaronson-Ambainis Conjecture via the
  completion framework", arXiv:2611.12795, which uses only "a special case of [Turturean's] certificate
  inequality, for which we provide a self-contained proof". So the mathematics is already being checked by
  experts; our contribution is only an independent machine replay and statement check.

## 2. The conjecture as printed (verified this session)
Aaronson–Ambainis, arXiv:0911.0996v3, Conjecture 6 (read from the arXiv PDF via Firecrawl, 2026-12-17):
"Let p : ℝ^N → ℝ be a polynomial of degree d. Suppose that 0 ≤ p(X) ≤ 1 for all X ∈ {0,1}^N, and
E_{X∈{0,1}^N}[(p(X) − E[p])²] ≥ ε. Then there exists an i such that Inf_i[p] ≥ (ε/d)^{O(1)}", with
Inf_i[p] := E_{X∈{0,1}^N}[(p(X) − p(X^i))²], X^i = X with the i-th bit flipped. (No 1/4 factor in Inf, no
factor in the variance.) The repo's quotation matches this wording. The ToC journal version (Conj. 1.7) was not read.

## 3. Exact formal statements (AaronsonAmbainis/Conjecture.lean, imports only Mathlib; read in full)
- `PrintedConjecture`: ∀ N d, ∀ p : MvPolynomial (Fin N) ℝ, totalDegree p ≤ d → (∀ X : Fin N → Bool,
  0 ≤ p(X) ≤ 1 with true↦1, false↦0) → ∀ ε > 0, (Σ_X (p(X) − (Σ_Y p(Y))/2^N)²)/2^N ≥ ε →
  ∃ i, (Σ_X (p(X) − p(update X i (!X i)))²)/2^N ≥ (ε/d)^7.
  Proved as `AaronsonAmbainis.aaronson_ambainis` (Main.lean).
- `ExplicitBound` (same, bound 8√15/(125π⁴)·ε^{5/2}/d⁶, real power) — `aaronson_ambainis_explicit`.
- `ExplicitBoundPM` (±1 cube, |p| ≤ 1, Inf with the ((·)/2)² normalisation, bound √15/(500π⁴)·ε^{5/2}/d⁶)
  — `aaronson_ambainis_pm`.
- `FbsDegreeBound → ExplicitBoundImproved` (Agarwal–Ben-David Thm 1.7 as an explicit hypothesis, not proved) —
  `aaronson_ambainis_of_fbsDegreeBound`. Conditional; not part of the headline.

Reading (ours + adversarial subagent): `PrintedConjecture` is a faithful, if anything stronger, formalization:
total degree ≤ d covers "degree d" and also non-multilinear polynomials; a fixed exponent 7 instantiates O(1)
(and since ε/d ≤ 1/4 it also implies the reading with a constant factor); ε ≤ variance is allowed. Edge cases:
d = 0 or N = 0 force variance 0, so Lean's x/0 = 0 never matters. Not vacuous: N = 1, d = 1, p = X₀, ε = 1/4
satisfies the hypotheses (Inf₀ = 1). `ExplicitBoundPM` matches the ±1 form: under f = 2p − 1, Var ×4, Inf
unchanged, and √15/(500π⁴)·4^{5/2} = 8√15/(125π⁴) (subagent, Python). Explicit bound ⇒ (ε/d)^7 because
c·d·ε^{−4.5} ≥ c·4^{4.5} ≈ 1.30 > 1 for ε ≤ 1/4, d ≥ 1.

## 4. Our term-level statement check (audits/aa/statement_check.lean)
Our own restatement of Conjecture 6 with our helper definitions (`ev01`, `E01`, `var01`, `inf01`, and a bit flip
`flipBit` written without `Function.update`, with a proof that it equals `Function.update X i (!X i)`), closed by
`AaronsonAmbainis.aaronson_ambainis`. Caveat (reviewer): only the flip is written independently; ev/E/var/inf
use the same encoding choices as the authors (true↦1, /2^N, totalDegree), so the check shows "our reading of
the printed conjecture = their statement", and its value rests on §2–3's comparison with the arXiv wording.

## 5. Machine replay (our run)
audit-generic.yml run 49983196645 (one job, ~25 min, dispatched once, 2026-12-17 05:22 UTC; public repo so runner
time is not billed). Log: results/aa-replay-49983196645.log.
- Checked out 2a6ceaef…; source scan: `sorry` only in AaronsonAmbainis/ (4 = the unimported comparator challenge)
  and verification/ (controls); one `axiom` line, in verification/control (the authors' own negative control).
- `lake build AaronsonAmbainis`: success (8790 jobs, 1 m 53 s; Mathlib oleans from the Mathlib cache, which the
  `--fresh` replay below re-checks).
- Our `collectAxioms`: all four theorems [propext, Classical.choice, Quot.sound]; non-standard list empty.
- Statement check (§4): elaborated ("EXTRA STATEMENT CHECK ELABORATED"); `AuditAA.conj6_exp7` depends on
  [propext, Classical.choice, Quot.sound] (read by us in the log).
- Planted-false control: leanchecker NegImportA exit 0 (as expected), `--fresh` exit 1 (rejected, as expected).
- `leanchecker --fresh AuditGeneric` (Lean core + Mathlib + project + our check, from an empty environment):
  exit 0, 15 m 51 s, 8.5 GB peak.
- nanoda (second kernel, Rust, commit 7aa17cf) on the lean4export (v4.33.0 tag) of the four theorems' closure:
  "Checked 46962 declarations with no errors", exit 0; permitted axioms only the standard three, hard error
  otherwise. nanoda on the planted-false export: panic, exit 101 (rejected, as expected).
  (The nanoda export is meant to cover the four theorems, not our AuditAA check; the latter is covered by leanchecker only.)

## 5a. nanoda coverage (verdict reviewer raised it as Critical; resolved 2026-12-17 Pacific)
Concern: nanoda checked 46,962 declarations here and 46,966 in the unrelated Online Steiner Forest audit; the first
log never showed the AaronsonAmbainis declarations inside main.ndjson.
Rerun: audit-generic.yml run 49986834996 (same inputs, one job, 34 min, success; log
results/aa-coverage-49986834996.log). Findings, read by us in the log:
- The export is byte-identical to the first run: main.ndjson 292,160,047 bytes, sha256 7d4c7064…e2a6 in both runs.
  So the coverage lines below describe the same file nanoda checked in run 49983196645 (and again here).
- Coverage (`grep -c '"<last name component>"' main.ndjson`, exact quoted string): aaronson_ambainis 1,
  aaronson_ambainis_explicit 1, aaronson_ambainis_pm 1, aaronson_ambainis_of_fbsDegreeBound 1; the string
  "AaronsonAmbainis" 48 times (names are interned per (prefix, string), and private names repeat module prefixes,
  so many entries are expected). 5,414,185 lines.
- nanoda main: "Checked 46962 declarations with no errors", exit 0; nanoda negative control: panic in def_eq, exit 101.
- What this does and does not show (adversarial review, H1/L2): the name-string count is 1 whether the string is a
  theorem's own name or only the prefix of a helper such as `aaronson_ambainis.proof_1` (names are stored once
  each), and the grep matched only the last component. So it separates "project absent from the export" (the
  original worry; ruled out) from "project present", but NOT "the four theorems checked" from "only helpers
  exported". nanoda's "Checked N declarations" does not itself list the roots either. A record-level check
  (tools/export_coverage.py: resolves name ids to full names and requires a thm/def record for each requested
  theorem; tested on a synthetic export incl. the helper-only case) is now in audit-generic.yml; it has not yet
  run on this export.
- Near-equal counts (46,962 vs OSF 46,966; M1): different file hashes are expected anyway because the requested
  theorems differ, so they do not by themselves rule out a mostly constant export. Better evidence that counts track
  the requested closure: across our audits nanoda counts range from 39,117 to 80,915. Both AA and OSF closures are
  presumably dominated by similar Mathlib material (OSF used lean4export v4.34.0, AA v4.33.0); we offer no further
  explanation of the near-equality.
- Whole module vs closure (L1): if lean4export exported more than the closure, more would be checked, not less, so
  this does not weaken coverage; 46,962 is far below all of Mathlib, so a closure is the likelier reading.
Record-level rerun (2026-12-18): audit-generic.yml run 50232077780 (same inputs, one job, 32 min, success; log
results/aa-record-50232077780.log). Read by us in the log:
- Export again byte-identical (292,160,047 bytes, sha256 7d4c7064…e2a6), so this is the same file nanoda checked in
  runs 49983196645 and 49986834996.
- tools/export_coverage.py: "RECORD scan: 287090 names, 46962 declaration records"; "RECORD
  AaronsonAmbainis.aaronson_ambainis: thm", same for _explicit, _pm, _of_fbsDegreeBound; "RECORD coverage: OK", exit 0.
  Each requested full name carries exactly one `thm` record (no duplicate, no def).
- nanoda main: "Checked 46962 declarations with no errors", exit 0 (12.5 s wall, 2 threads, 332,576 KiB ≈ 325 MiB max RSS); control panic
  in def_eq, exit 101. The tool's record count (thm/def/axiom/opaque/quot records plus each inductive type, ctor and
  rec) equals nanoda's count exactly: consistent with nanoda loading every declaration record; it does not show each was checked.
- What this still does not show: that nanoda type-checked each target record's value against its type (rather than,
  say, skipping it). nanoda's speed (8–15 s for ~47k declarations across our runs) is not by itself evidence either
  way. The NegA control is a separate tiny file. So a targeted mutation control was added: tools/mutate_export.py
  replaces aaronson_ambainis's proof term id with aaronson_ambainis_explicit's (one line changed, types differ);
  nanoda must reject. Run 50448531627 (2026-12-19 UTC, 32 min, success; log results/aa-mutate-50448531627.log):
  export byte-identical again (same sha256), RECORD coverage OK, nanoda main "Checked 46962 declarations with no
  errors" exit 0, NegA control def_eq panic exit 101. Mutation: "MUTATE AaronsonAmbainis.aaronson_ambainis: line
  5396445, value 5062781 -> 5067637 (donor …_explicit); types 5062761 vs 5067519"; nanoda mut exit 101 but the panic
  is in the PARSER (src/parser.rs:591, "(idx as usize) < self.dag.exprs.len()"): the donor's proof-term id is defined
  later in the file than the target record, so nanoda rejected an ill-formed file, not an ill-typed theorem.
  **Mutation control INCONCLUSIVE** (exactly the reviewer's H3a prediction). Fix: mutate_export.py now refuses a donor
  defined after the target and checks levelParams; the workflow retries with target/donor swapped (target
  _explicit, donor aaronson_ambainis, whose record precedes it), keeps the panic message (`grep -A2`), and prints loud
  verdict lines. Rerun with hardened workflow: run 50451762586.
- **Run 50451762586 (2026-12-19 UTC, job 28 min 31 s per log timestamps (28 min 41 s in the run summary incl. queue), success; log results/aa-mutation-50451762586.log), read 2026-12-19
  Pacific.** Export byte-identical again (292,160,047 bytes, sha256 7d4c7064…e2a6, 5,414,185 lines); RECORD coverage OK
  (all four `thm`). First ordering refused as designed ("MUTATE error: donor record (line 5401515) after target (line
  5396445)"). Swapped ordering: "MUTATE AaronsonAmbainis.aaronson_ambainis_explicit: line 5401515, value 5067637 ->
  5062781 (donor AaronsonAmbainis.aaronson_ambainis); types 5067519 vs 5062761; donor line 5396445"; "lines changed: 1,
  lines differing on re-read: 1". nanoda main "Checked 46962 declarations with no errors" exit 0 (12 s); NegA control
  panic at src/tc.rs:1006:71 "assertion failed: self.def_eq(u, v)" exit 101; **nanoda mut: same panic site,
  src/tc.rs:1006:71 "assertion failed: self.def_eq(u, v)", exit 101** (wall 11.9 s; not informative: with 2 threads the other thread keeps checking until join,
  tc.rs:155-183. A parse error is ruled out by the panic site, and the earlier parser failure died at 3.29 s). "MUTATION CONTROL rejected"; "NANODA MAIN FAILED" and "ACCEPTED (bad)" absent.
- Panic site, checked in nanoda source at the pinned commit 7aa17cf (fetched this session): src/tc.rs:1006 is
  `pub fn assert_def_eq(&mut self, u, v) { assert!(self.def_eq(u, v)) }`. Its callers in src/tc.rs are the
  declaration check (line 92: inferred type of a definition/theorem/opaque value vs its declared type) and argument /
  let-binder type checks in inference (lines 607, 718); the rest are in src/quot.rs (Quot setup, unaffected by the
  change). All are type-checker assertions, not parser errors. The log has no backtrace, so WHICH caller and which
  declaration failed is not shown.
- Reading: the two files differ in exactly one line (the target's `value` field), main passes and mut fails a
  def_eq assertion. The only change is that `_explicit`'s value now proves `aaronson_ambainis`'s statement (types are
  different propositions: exponent-7 bound vs explicit c·ε^{5/2}/d⁶ bound). So nanoda type-checks `_explicit`'s value
  against its type, or at least some check that depends on that value. Inference: since one code path processes every
  `thm` record, the other three theorems are checked the same way, but no mutation was applied to them, so for
  `aaronson_ambainis`, `_pm` and `_of_fbsDegreeBound` this is inference, not a direct control.
- Caveats on this control: (a) no backtrace / declaration name; nanoda CAN unfold theorem values (tc.rs:1193 get_applied_def with an
  Opaque hint; env.rs:324), so failure inside a declaration that uses `_explicit` is not excluded; it would still mean the changed value was examined by the
  type checker; (b) lean4export is still trusted to produce faithful records; (c) both kernels see the same
  elaborated terms; (d) only one mutation, on one theorem, in a single run (deterministic check; main passed in four runs). The donor
  record precedes the target, so the donor proof does not reference `_explicit` (no circular mutant). Next dispatch:
  RUST_BACKTRACE=1 and one nanoda thread for the mut run, and a mutation of the headline theorem with an earlier donor.
- Adversarial review of this upgrade (subagent, 2026-12-19 Pacific): no Critical; High: timing argument invalid,
  duration misquoted; Medium: scope of "second kernel", caveat (a) real, §6 date retroactive; Low: single run, thread
  not tied to a declaration, donor-not-dependency. All fixed above/in §6. Reviewer confirmed every `thm` record goes
  through tc.rs:88-92 and check_all_declars skips none.
Residual caveats: (1) record-level coverage DONE; targeted mutation control DONE for `_explicit` only (above); (2) lean4export is trusted; (3) both kernels consume
the same elaborated declarations; (4) our AuditAA statement check is covered by leanchecker only, not nanoda.
Earlier audits (OSF, ED, UGC, TC0, Goel, Cruz, Ni; M2): their exports were never coverage-checked and some used
other workflows; their second-kernel (nanoda) coverage is UNVERIFIED and they should be read as one-kernel results
plus an unverified nanoda pass until rechecked.

## 6. Verdict
**CONFIRMED as formally stated 2026-12-16 Pacific / 12-17 UTC (Lean kernel, `leanchecker --fresh`); second kernel (nanoda, shared inputs) established 2026-12-19 Pacific: record-level coverage + targeted mutation control on `_explicit`; the other three theorems by the shared code path.** The four theorems of Main.lean at
commit 2a6ceae, and our check, typecheck in the Lean kernel replayed from an empty environment
(`leanchecker --fresh`, which re-checks the downloaded Mathlib oleans' declarations but not that they match
Mathlib's source; our control shows `--fresh` rejects a bad declaration in an imported module) using only the
standard axioms. nanoda checked the export without errors, and all four theorems are `thm` records in it (record-level
check, §5a); nanoda rejected a one-line mutation of `_explicit`'s proof term in its type checker (§5a); our AuditAA check is leanchecker-only. `aaronson_ambainis` proves our own transcription of Aaronson–Ambainis
Conjecture 6 (arXiv:0911.0996v3 wording, verified) with exponent 7: Inf_i[p] ≥ (ε/d)^7.
Scope: (1) a statement about the formal objects (MvPolynomial over ℝ, total degree, uniform sums over Fin N → Bool),
which we and the reviewer read as a faithful, slightly stronger form of the printed conjecture; (2) the
improved-constant theorem is conditional on Agarwal–Ben-David Thm 1.7 (an explicit hypothesis);
(3) we did not read the paper or check the mathematics by hand, and trust Lean/Mathlib's kernel-level
foundations (the kernel checks elaborated terms produced by the same toolchain). Consistent with independent expert
follow-ups already public (§1), which we did not read in full. Bearing on P vs NP: none directly; it concerns
quantum vs classical query complexity (Aaronson–Ambainis Theorem 7 consequences).

## 7. What was not done
- The paper (arXiv:2611.09773) and the two expert follow-ups were not read; no mathematical check of the proof.
- No source-level read of the 85 proof files beyond a keyword scan (sorry/axiom/native_decide/implemented_by/
  extern/unsafe/opaque/set_option/macro/elab/syntax/notation: only hits in comments, and `sorry` only in the
  unimported Comparator/Challenge.lean). Kernel replay is what carries the weight, not this scan.
- Comparator (`lake comparator --paranoid`) not run by us (audit-comparator.yml needs Lean ≥ v4.35.0; this is 4.33.0).
- Optional: our own small counterexample search (subagent: scipy SLSQP, n ≤ 4, 150 restarts; min of
  Inf_max·d⁶/Var^{5/2} was 32 at d = 1, ≥ 1024 at d = 2, vs c ≈ 0.0025) — local search, says nothing asymptotic.

## 8. Adversarial review log
Subagent (did not write the statement check), 2026-12-17: no Critical. High: (1) conjecture wording only from
the authors' quote → fixed, verified from arXiv v3 PDF (§2); (2) `#print axioms` on our check only prints, does
not fail → handled by reading the output (§5) and the workflow's hard non-standard-axiom filter on the four
theorems. Medium: (3) check only partly independent → stated in §4; (9) all risk is in the proof, so the verdict
must rest on the replay. Low: typecheck risks small (it elaborated), statements faithful, arithmetic correct.

Second subagent (verdict + log), 2026-12-17: Critical — nanoda export coverage unshown, near-identical decl counts
with the OSF audit (§5a; verdict downgraded to one kernel, rerun dispatched). High — "two independent kernels"
overclaim (shared oleans, lean4export trusted, our check only in leanchecker) → reworded. Medium — `--fresh` scope
vs Mathlib cache, control only covers imported modules → stated in §6. Low — Mathlib version/manifest rev and the
identity of the 4 `sorry` hits come from our local clone, not the CI log; "8.5 GB" = 8,520,452 KB.

Third subagent (coverage rerun, §5a), 2026-12-17 Pacific: no Critical; all quoted numbers match the logs. High —
(H1) a name-string count does not show the theorem record was exported (helper prefixes); (H2) Status line dropped
that caveat → both fixed: wording downgraded, record-level checker tools/export_coverage.py added to the workflow.
Medium — (M1) "coincidence" argument weak (hash difference expected; lean4export versions differ) → reworded;
(M2) earlier audits' nanoda results overstated → now "coverage unverified". Low — whole-module vs closure, nanoda
count lists no roots, AuditAA leanchecker-only → all added.
