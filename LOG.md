# Research log

## 2026-12-06 — setup
- Wrote `circuit_sat.py`: SAT encoding of "f has a B2 circuit with exactly g gates"
  (selection vars per gate input pair, 4 truth-table vars per gate, value vars per
  input row; forbids constant/degenerate gates; every non-output gate must be used).
  Minimizer tries g = 1, 2, … so the first SAT gives an exact minimum (all smaller g UNSAT).
- Solver: CaDiCaL 1.5.3 via python-sat.
- Sanity test (`test1.py`): XOR2=1, AND3=2, PAR3=2, MAJ3=4, PAR4=3 — all match the
  expected values, each in under 0.1 s. Every circuit re-simulated correctly.
- MAJ5 (5 inputs) did not finish within ~4 minutes. Encoder needs symmetry breaking
  before 5-input functions are practical.

## 2026-12-06 — adopted methods from major AI-assisted math results
- Reviewed FunSearch, AlphaEvolve (arXiv:2509.18057), DeepMind formal proof search
  on Erdős problems (arXiv:2605.22763, 2601.22401) and OpenAI's Navier–Stokes post.
  Common core: creative generator + strict automatic verifier; parallel variants;
  speed up the verifier; literature check against rediscovery; human review.
- Added a "Method" section to CLAUDE.md and new NEXT.md items: proof-checked UNSAT
  lower bounds, multiprocessing, FunSearch-style upper-bound search.
- Checked: pysat Glucose4 emits DRUP proofs (`with_proof=True`). Machine has 2 cores.
- Not available: installing Lean via its installer script and fetching drat-trim
  were blocked in this environment. Plan: write a small independent RUP checker
  in Python instead; Lean only with owner's approval.

## 2026-12-06 — Lean added (owner approved the download)
- Installed official Lean 4.35.0 (Linux release, ~594 MB) in the interactive session only.
- New `lean_export.py`: writes each found circuit to `lean/<NAME>.lean` with a theorem,
  proved by `decide`, that the circuit computes the target truth table on every input.
- Lean 4.35.0 accepted all five: XOR2 (1 gate), AND3 (2), PAR3 (2), MAJ3 (4), PAR4 (3).
  This independently checks UPPER bounds only; lower bounds still rely on SAT.
- Lean is NOT available in scheduled runs (download needs owner approval each time).
  Scheduled runs should still export Lean files; they get checked in interactive sessions.

## 2026-12-06 — Lean CI
- Added GitHub Actions workflow `lean-check.yml` (owner approved). First run: success, 40 s, all 5 Lean proofs pass on GitHub's servers.

## 2026-12-06 — project refocused on P vs NP itself
- Owner chose to attempt P vs NP directly (Millennium Prize). Clay bar: qualifying publication, 2-year wait, general acceptance.
- New brief: barrier checks, literature checks, adversarial review, Lean for finite lemmas, no public claims.
- Two tracks: A = main problem, B = improve explicit linear circuit lower bounds (realistic, publishable).
- Circuit-size tooling kept for Track B.

## 2026-12-06 — first research session (interactive)
- Wrote ideas/00-landscape.md (approaches + barriers), 01-linear-lower-bounds.md (Track B),
  02-algorithmic-method.md (Track A pick: Williams' method).
- Key finding: the B2 frontier moved. Mishra & Santhanam, ECCC TR26-260 rev. 1 (3 Nov 2026,
  preprint) claims 4n − O(log n) for affine dispersers, beating Li–Yang's 3.1n (STOC 2022).
- Adversarial review (separate subagent) found 4 substantive issues, all fixed:
  wrong reason for Williams' method avoiding natural proofs (it's constructivity, not
  largeness); missing gate-elimination limits result; Mishra–Santhanam function was
  identifiable; Yianni–Allahyar 17/7 n bound is below 3n and needed context. Plus 4 minor fixes.
- Recorded 3 known dead ends in DEAD_ENDS.md.
- Status: survey stage. No claims.

## 2026-12-06 (later) — state of play; proposed pivot to auditing
- Read Mishra–Santhanam rev. 1 §1: proof was AI-elicited; authors think 4n is near gate
  elimination's limit; a community Lean formalization is already underway (cslib-frontier #4322).
- Found via the kingy.ai P vs NP tracker: Oct–Dec 2026 wave of AI-lab claims (VP ≠ VNP by
  OpenAI and Anthropic, ETH-refutation claims, superlinear Ω(N (log N)^σ) Boolean circuit bound
  for element distinctness from OpenAI's 9/4 matmul preprint). All preprints.
- Conclusion: we can't out-discover labs; the useful, recognized niche is independent
  verification. Wrote ideas/03-state-of-play-dec-2026.md; new top task: audit the
  tensor-network → Boolean-circuit translation behind the element-distinctness bound.

## 2026-12-06 — audit: element distinctness superlinear bound (step 1)
- The circuit→network translation was already Lean-checked by Rickard Robin (rille111 repo),
  with a second kernel (nanoda) on the full closure. So the real open gap was whether the
  formal statement means what's claimed.
- Read every definition in `circuit_lower` (Robin's file + openai/math Network, FunctionNetwork,
  ListBounds at commit 231fff3). Verdict: statement is faithful (B2 circuits, record
  distinctness, Ω(n (log n)^σ)). Separate adversarial subagent found no flaw.
- Open: independent replay of the full kernel check (needs approval); expert review.
- Written up in audits/element-distinctness-superlinear.md.

## 2026-12-06 — 3-SAT audit complete
- Independent Actions rebuild + leanchecker --fresh replay of Yianni–Allahyar package: passed, standard axioms only.
- Verdict: confirmed as formally stated; caveat: bound < ~2.1n at every physically possible n; 17/7 only asymptotic (log bound vacuous until n ~ 2^225).

## 2026-12-06 (scheduled) — element-distinctness replay results: partial
- Read Actions run 47746781219 via API (artifact blob host blocked from sandbox; artifact also
  turned out empty — path bug). Build + elaboration clean; axioms standard only; printed
  `circuit_lower` statement matches audit §2(e); `leanchecker --fresh` silent, exit 0, ~8 min.
- Adversarial subagent: conclusion not warranted — no negative control, `--help` call ran 16 min
  with no output, logs lost, no pipefail, axioms printed by Robin's own file. Verified against
  timestamps (I had first mis-attributed 24 min to the fresh replay). Downgraded to partial.
- Pushed `audit-element-distinctness-v2.yml` with fixes and a kernel-skipped false-theorem control.
  Same approved build, rerun. Result to be read next session.

## 2026-12-07 — both audits complete
- v2 element-distinctness replay (scheduled session's job): its planted-false-theorem control had a
  syntax error, so it never ran. Built a standalone control job (Lean 4.34.1 + 4.35.0): `--fresh`
  rejects a planted false theorem one and two imports away; non-fresh lets it through; `#print axioms`
  reports it as axiom-free. So `--fresh` exit 0 = full transitive kernel replay.
- Element distinctness: CONFIRMED as formally stated (fresh replay 12 min, 473k constants, standard
  axioms; statement checked in §2). Shared caveats: same kernel/binary/Mathlib cache as Robin.
- 3-SAT 17/7: CONFIRMED as formally stated, with the size caveat.
- Adversarial reviewer on the replay conclusion: asked for transitive control (done), Mathlib rev
  noted, shared-kernel caveat stated. Tomar: triaged, skip. Zhou arXiv:2611.38525 (145 pp, no Lean)
  extends the element-distinctness bound to SAT encodings — depends on the audited result; too big to audit.

## 2026-12-07 (evening, interactive) — second kernel + new audit
- nanoda second-kernel job for element distinctness: run 1 rebuilt the export independently and its
  SHA-256 **matches Robin's byte for byte** (e5390fa9…), so both checks are of identical proof data;
  nanoda then stopped at once (this version does not create the pp output file) — fixed, rerunning.
- New audit: Brilliant/OpenGoat edge function on forests (|E| + τ − 1 exact). Statement check done;
  **independent SAT check: all 72 non-isomorphic forests on 2–7 vertices match, C4/C5/C6 match**;
  adversarial reviewer found no substantive flaw (3 precision fixes). Prior work: upper-bound
  construction likely folklore (vertex-cover representation); lower bound status unknown.
- Lean replay job hit two script bugs (grep exit code under pipefail; the four statement modules
  cannot be imported together: name clash `Helpers.getD_ofFn` in Parity3 vs OrChain — a minor
  hygiene finding). Fixed; per-statement replays running.

## 2026-12-07 (late) — nanoda passed; edge-function audit complete
- nanoda @7aa17cf: 45,579 declarations, no errors; planted false theorem rejected; export identical to Robin's. Element distinctness now confirmed by two kernels.
- Edge-function forests: Lean replay passed (4 statements, ~7 min each, standard axioms, control OK on 4.36.0). Confirmed.

## 2026-12-08 (scheduled) — UGC job still building; SAT tooling validated on 3 inputs
- Unique Games audit job 47977117184: still in step 8 (build of the solution module) after >2 h at 05:30 UTC.
  Did not start a duplicate. Risk noted in NEXT.md: 355-min job timeout.
- Tried to read the kingy.ai tracker for the next audit candidate: fetch permission not granted in this
  unattended run; did not work around it. Candidate selection deferred.
- Tooling (parked Track B item): exact B2 circuit size of all 256 3-input functions computed two
  independent ways (SAT via circuit_sat.py; plain BFS over sets of computed functions). 0 mismatches;
  distribution {0:8, 1:30, 2:114, 3:80, 4:24} (negated literals counted as size 0).
- Adversarial subagent: no flaw in BFS minimality, SAT encoding completeness, or NPN invariance;
  asked that the size-0 convention be stated (done) and noted UNSAT answers are uncertified.
- 4-input NPN computation (222 classes) too slow here (one class > 100 s); pushed to Actions
  (`sat-sizes-4input.yml`). This is tooling validation only — no bearing on P vs NP.

## 2026-12-09 UTC (scheduled) — Unique Games audit complete: confirmed by two kernels
- Read Actions run 47977117184 (all steps success, 3 h 14 min): 0 sorry/axiom/native_decide in the
  478-file tree; axioms of theorem11 = propext, Classical.choice, Quot.sound; `leanchecker --fresh`
  full replay exit 0 (37 min), planted-false control rejected; nanoda "Checked 71042 declarations with
  no errors" on a 682 MB export, planted-false control rejected (exit 101).
- Definitions vs challenge: solution's Model.lean is byte-identical to the challenge file's lines 1–225
  (only the `sorry` theorem omitted); theorem11 statement text identical; no global instances/notation
  on ℝ found. Hidden instance arguments not term-compared (small residual risk, recorded).
- Adversarial subagent: no fatal issue; fixed a wrong count of printed names, softened "identical",
  added binder-name note on nanoda's print, narrowed "first second-kernel check" to "first public we found".
- Verdict: confirmed as formally stated (audits/unique-games-theorem.md). Hardness-of-approximation
  result; no bearing on P vs NP. Key log lines saved in results/.
- Noticed: 4-input SAT sizes job 47995642595 finished (success) — not yet read.

## 2026-12-09 — TC0-Frege audit complete
- Uezato–Sonoda: 21 theorems standard axioms; leanchecker --fresh pass (42 min); nanoda 76,943 decls pass; controls rejected. Size caveats recorded (width bound only beyond n ~ 2^(2^18) for k=3; L-bound only for sparse CNFs). Stale docstring in Compile/Laws.lean; thm_main vacuous form.

## 2026-12-09 (interactive, late) — Goel + Cruz audits started
- Goel Exact Matching: statement read. Headline (Cor. 1) is conditional on A26 = Anthropic's VP≠VNP
  preprint; TM running time not formalized. Verified Goel's copy of A26 is textually identical to
  anthropics/formal-math vp-vnp/Statement.lean. KI04 Cor 7.4 is proved, not assumed. Replay running.
- Cruz NTIME[t] ⊆ DSPACE[t/√log t], NTIME[n] ⊊ DSPACE[n]: definitions textbook-faithful; adversarial
  subagent found no faithfulness flaw. Literature: Ben Daniel arXiv:2611.01884 cites Cruz's 1 Nov
  draft with an extra (log log t)² factor; the Lean at f2cdebc states the stronger bound. First
  dispatch cancelled (missing CountingFinal import), re-dispatched.
- 2026-12-10 01:10 UTC: Goel replay done: --fresh exit 0 (4 m 56 s), nanoda 46,287 decls OK, controls
  rejected. Verdict confirmed-as-stated, conditional headline. Found and fixed a workflow logging gap
  (AXIOMS lines lost to tail -80). Ding 2CNF triaged and deferred.
- 2026-12-10 02:05 UTC: Cruz replay done: build 30 min, standard axioms for all 11, --fresh exit 0
  (13 m 52 s), nanoda 39,117 decls OK, controls rejected. Verdict confirmed-as-stated.
- 2026-12-10 02:20 UTC: Added audit-comparator.yml (Lean's built-in `lake comparator --paranoid`, bubblewrap
  sandbox, negative-control configs). Dispatched for Cruz, Goel and TC0 (public commit).
- 2026-12-10 03:40 UTC: Comparator --paranoid: Goel 35/35 okay (6 kernels); Cruz cross + general okay
  (6 kernels), and all 4 negative controls rejected (2 statement mismatch, 2 sorryAx). Ni replay
  (audit-ni-primes.yml) building; TC0 comparator still running.

## 2026-12-10 ~05:15–05:45 UTC (scheduled) — Ni prime-algorithm audit complete
- Read Ni replay run 48458170817: build 47 min; axioms of the three endpoints = propext,
  Classical.choice, Quot.sound; endpoint types ascribe to the Mathlib-only MainResults Props;
  `leanchecker --fresh` exit 0 (27 min), planted-false control rejected; nanoda "Checked 80915
  declarations with no errors", control rejected (exit 101).
- Adversarial subagent on the verdict: no fatal issue. Fixed: lean4export tag v4.33.1 does not exist
  (built master 26cd00e9); kernel replay does not prove cached Mathlib oleans match source (now a stated
  trust item); step status is weak evidence under `set +e`; wording. It also flagged the workflow's filter
  of lake "has local changes" lines (its count of 2 hits was the echoed command text, not warnings).
- Added `audit-ni-pins.yml` (bootstrap only): every checkout at its pin, clean status/diff, matches the
  manifest; Mathlib TM2/PrimeCounting files hashed. Residual: not re-checked after the build step.
- Verdict: confirmed as formally stated (N^{o(1)}-time exact prime counting/summing/finding on a finite
  multi-stack Mathlib TM; existential constant). No bearing on P vs NP.
- TC0 comparator run 48462704157 still running (2 h 25 min); to read next session.


## 2026-12-11 ~04:20 UTC (interactive) — TC0 comparator read
- Run 48462704157: `lake comparator --paranoid` on TC0-Frege public commit cf28672: okay, six kernels
  (74,804 decls). Closes the "authors checked 92cd523, not the public commit" caveat in audits/tc0-frege.md.
- 2026-12-11: Tooling validation done: SAT exact sizes for all 222 NPN classes of 4-input functions,
  expanded to 65,536 functions, match the published table (Soeken et al. ISMVL 2017 Table I, from
  Knuth 7.1.2) in every row. Triage: Mintpath repo unavailable; wire-bound and Guo papers lack Lean.


## 2026-12-11 ~04:15 UTC (parallel session, run on request; overlaps the entry above) — TC0 comparator on the public commit read
- Run 48462704157: `lake comparator --paranoid` on shosonoda/lean-cs cf28672 (public main), 21 theorems:
  "Your solution is okay!", exit 0, 2 h 48 min. lean4lean (74,801 decls), nanoda, con-leche, con-ron
  (74,804) and Lean's kernel visibly accept; leanchecker-paranoid's line fell outside the 60-line tail.
  Closes the "authors checked 92cd523, not the public commit" caveat. No negative control in this run.
- Adversarial subagent: numbers all match; softened claims resting on Comparator's design rather than the
  log; recorded that `lake exe cache get` runs unsandboxed. Workflow now prints every checker verdict line.
- Next audit candidate selection blocked: the tracker fetch permission was not answered; did not work around it.

- 2026-12-11 ~05:40 UTC: Wrote proof_check.py (independent DRUP checker; self-tests incl. 3 corrupted-proof
  controls) and certify_sizes.py; dispatched certification of all 4-input class sizes (24 shards).
  Started OpenAI VP≠VNP audit (no independent check listed on the Dec 3 tracker); generic workflow gained a
  term-level statement-match option (renamed challenge copy must accept the proof term).

## 2026-12-11 ~05:15–05:50 UTC (scheduled) — VP≠VNP audit: VP ⊆ VNP lemma machine-checked
- NEXT.md's top item (pick an audit) was already effectively done by the previous session (OpenAI VP≠VNP);
  updated NEXT.md so the VP≠VNP audit is the explicit top item.
- Replay 48714942440 still building at 63 min; certification 48714371766 still running (12/24 shards done).
- Closed the review's open Low item: `audit-lean/VPsubVNP.lean` proves VP ⊆ VNP and
  (IsVP ≠ IsVNP) ↔ ∃ VNP family not in VP for the challenge's exact definitions (CI-verified verbatim
  copy). New workflow `vpvnp-sanity.yml`; run 48721421034 success, standard axioms, control rejected.
- Adversarial subagent: no Critical/High; copy byte-identical; no trivial route to `≠` in the definitions.
- Literature: search found press coverage (Nov 24–Dec 1) saying no human has checked either lab's VP≠VNP
  proof; no independent Lean replay of OpenAI's found in search snippets (not exhaustive).
- Status: audit in progress; no verdict yet. Nothing here bears on P vs NP directly.
- 2026-12-11 ~12:15 UTC: VP≠VNP replay attempts failed for tooling reasons (disk, memory, then missing
  `lake update` patch step; fix prepared). GitHub Actions now refuses to start jobs (billing/spending limit);
  told Sebo. Certification: 1,089/1,101 tasks verified locally with the new C checker; the 12 six-gate
  refutations for size-7 classes are running locally (first one >1 h so far).
- 2026-12-11 ~13:00 UTC: Certified all 222 4-input NPN class sizes (1,101 tasks, 0 failures) with our own DRUP
  checkers; the 12 heavy refutations became feasible (seconds instead of >1 h) with two extra
  symmetry-breaking rules, argued sound and cross-checked on all smaller classes. Reviewer pass running.
- 2026-12-11 18:20 UTC: Sebo: no charges, ever. Added the money rule to CLAUDE.md (Actions limit stays $0,
  free minutes only, estimate before dispatch, queue big runs until the monthly reset).
- 2026-12-11 ~19:30 UTC (local compute only): Certified MOD3 exact sizes for n=3,4 (match Knuth, TAOCP 4 F6
  ex. 480); n=5 r=1 refutations up to g=7 verified, g=8 running. ideas/04-mod3-exact-sizes.md. n=6 r≠0
  (open per Knuth/Kulikov) judged out of reach for our encoding.
- 2026-12-12: MOD3 n=5 r=1: refutations g≤7 certified; g=8 run was killed during an idle pause (background
  jobs don't survive). Track A: Tell lecture 11 open problems recorded (ideas/05); tentative pick OP2.

## 2026-12-11 (scheduled) — Track A: barrier + literature check of Tell OP2 (THR∘THR); VP≠VNP blocked
- Top item (VP≠VNP replay) needs GitHub Actions; jobs are refused since the free minutes ran out. Per the
  money rule: no retry, no dispatch; marked blocked in NEXT.md with a minutes estimate for after the reset.
- Did the next workable item: ideas/06. Found Chen–Tal–Wang (ECCC TR26-039, 2026): E^NP needs n^{2.5−ε}-size
  THR∘THR via a CAPP-type algorithm for XOR of two THR∘THR circuits + Williams' method — the exact route we
  were considering, done by experts. Also Chen–Williams CCC 2019 (quoted correctly; ideas/05 had misquoted it),
  Chen 2018 (arXiv:1805.10698), Nag TR26-167 (near-cubic wires; expert comment doubts it), Reitwießner TR26-330.
  arXiv:2612.00720 not read (fetch permission unanswered; not worked around).
- Adversarial subagent: no Critical; 2 High (relativization reasoning wrong; Williams 2013 equivalence is with
  P-natural properties, for NEXP) and 3 Medium (wires vs gates incomparable, etc.) — all fixed in ideas/06.
- Decision: OP2 deprioritized for Track A (not a dead end: no barrier kills it, but no angle for us).
  New top local item: Track B triage of Nag TR26-167. No Lean added; no CI used.

## 2026-12-12 ~21:20 UTC (scheduled) — Track B triage of Nag TR26-167 (near-cubic wire bounds)
- Top item. Cloned github.com/devnag/near-cubic-wires at a17f32b; read README, Challenge/Check, Statement.lean
  (model, Theorem 2.5, several bindings), paper v3 §1. ECCC page not read (fetch permission unanswered; not
  worked around).
- Findings: the Lean theorem is the fixed-advantage version only (n³/log⁵ SYM∘THR, n³/log⁹ THR∘THR wires), and is
  conditional: nine published results (CTW26, CW19, Williams14, HLW06, RS62, MW20, CLW20 ×3) are hypotheses; four
  carry author corrections/derivations. Grep of 8,565 files: no axioms/native_decide/unsafe; only intentional sorry.
  Circuit model, wire count, agreement and E^NP model read as faithful (by hand). Build needs ≥96 GB RAM, 66 GB
  disk → replay infeasible on free runners, ever; recorded so it is not queued.
- Numeric transcription checks (audits/nag-scripts/check_hlw_rs.py): HLW06 λ(G_n) ≤ 5√2 for n=2..45 (max 6.388);
  RS62 (3.14) holds on [563, 2·10⁶] (min margin 0.62). Evidence, not certificates.
- Adversarial subagent: no Critical; High (H8 binding misdescribed) and Mediums fixed in the audit file.
- Status: triage complete, no verdict; no bearing on P vs NP. No Lean added; no CI used.

## 2026-12-13 (interactive, on Sebo's "do it all") — Track A OP3 check; ECCC page read; MOD3 g=8 started
- Sebo asked to run everything queued. VP≠VNP replay still needs Actions minutes → not dispatched (money rule).
- Fetches: ECCC TR26-167 page read (Goldreich comment + author reply now in audits/nag-near-cubic-wires.md §6b).
  kingy.ai tracker, arXiv:2612.00720 and ECCC TR23-038 blocked again (permission prompts timed out); not worked
  around.
- Track A: OP3 (NP ⊂ P/poly ⇒ PH ⊂ i.o.-P^NP/n ⇔ P^NP ⊄ SIZE[n^k] ∀k, CMMW19) — ideas/07. Found Hirsch–Volkovich
  "The Ultimate Karp-Lipton Collapse" (arXiv:2611.16096, Nov 2026): NP ⊆ P/poly ⇒ PH = OM; "Fixed-polynomial lower
  bounds for OM remain open." Deprioritized (expert frontier, no finite sub-question for us).
- Adversarial subagent on ideas/07: no Critical; 2 High (natural-proofs paragraph wrong — RR does apply for
  "every k"; barrier wording) and 4 Medium fixed. Algebrization unchecked: blocking if OP3 is resumed.
- MOD3 n=5 r=1 g=8 refutation started locally (certify_symmetric.py --lower-only 8); result to be added when done.
- 2026-12-13 later: MOD3 g=8 solve still running after 2 h 07 min (binary DRAT proof 3.45 GB, growing); not
  finished this session. Found that pysat loads the whole proof into Python at the end (would likely exhaust
  8 GB) → added `--stream` mode + drat_bin2text.c (validated g=4..6, identical lemma counts). Next g=8 attempt must
  use `--stream` and needs a multi-hour uninterrupted session; not suitable for 40-min scheduled runs.

## 2026-12-13 ~21:20 UTC (scheduled) — Track B: 3×3 matmul rank over F2 (Rudich–Rousseau ≥22, Tomar =23)
- Top item: kingy.ai tracker finally read (Firecrawl scrape; page modified 2026-12-11). cs records with formal
  artifacts: VP≠VNP (Anthropic, OpenAI), ETH refutations (OpenAI, Anthropic; crowded, third-party replays exist),
  matmul ω=9/4, RR 3×3 recursive ≥22 ("no independent semantic audit"), online Steiner Forest, k-server, others.
- Picked RR (arXiv:2610.01639). Literature check found Tomar arXiv:2610.11823 (v3 19 Oct): rank over F2 = 23,
  Lean, kernel-only proof over 14.2 M modules (~530k vCPU-h), importing a port of RR's definitions.
- RR Lean zip (82 MB, Zenodo) unobtainable here (shell blocks zenodo; Firecrawl 50 MiB cap; no Actions minutes).
  Tomar repo cloned from GitHub; final statement read (as printed in authors' Check.out) — faithful ⟨3,3,3⟩ tensor
  over ZMod 2. KMod meta library uses kernel-checked addDecl only. No independent kernel ran on Tomar's full
  closure (authors' own statement); 0.1% sample does not cover cases II/I/I13.
- Independent finite check: audits/rr-tomar-scripts/wang_orbits.c — Wang's table has 496 classes,
  rows 1 3 14 68 162 162 68 14 3 1 (match); no-transpose control 710. results/wang_table_orbits.txt.
- Adversarial subagent: no Critical; 3 High (RR "equivalent"→"implied by"; Tomar defs only from Check.out;
  port identity unverified), 3 Medium, 2 Low — all fixed in audits/rank-3x3-matmul-f2.md.
- Status: partial audit, no verdict on either proof; no bearing on P vs NP. No Lean added; no CI used.

## 2026-12-15 ~05:20 UTC (scheduled; 2026-12-14 evening Pacific) — Track A: barrier + literature check of Tell OP1 (SYM circuits)
- Top item. Re-read Tell lecture 11 PDF (Firecrawl): exact OP1 wording recorded; "size" ambiguous (wires vs gates).
- Observation L1 (elementary): any symmetric function of k bits has a B2 circuit of ≤ 11k + 5 gates (adders + mux
  tree; DKKY IPL 2010 has 4.5n + o(n)), so SYM circuits with w wires have ≤ 16w-gate B2 circuits. Finite check
  sym_to_b2.py: exhaustive evaluation, all symmetric functions k ≤ 7, 200 random for k = 8..14, all pass
  (results/sym_to_b2_check.txt). Consequence: OP1-NP (wires) is a special case of "NP needs ω(n) B2 gates".
- Literature: Tamaki ECCC TR16-100 (depth-2, O(n²/log^b n) SYM+THR gates vs E^NP — gates reading, depth 2 known);
  Bhattacharjee preprints.org Nov 2026 (E^NP superlinear wires incl. symmetric gates, via OAI26; unaudited);
  Pago arXiv:2604.04760 (different "symmetric" notion, irrelevant); Sakai et al. JCSS 2019 and CGPT FOCS 2006 only
  as summaries/excerpts (unverified). ECCC TR23-038 not pursued (not relevant to OP1 after all).
- Adversarial subagent: no Critical; 1 High (L1 proof ignored half adders — bound still holds, proof fixed),
  5 Medium (Valiant type mismatch, outdated best-B2 bound, relativization paragraph backwards, barrier check
  incomplete, loose count) and 5 Low — all fixed in ideas/08.
- Status: deprioritized; barrier check incomplete. No bearing on P vs NP. No Lean added; no CI used.

## 2026-12-15 evening Pacific / 2026-12-16 ~04:00 UTC (Sebo asked to run now) — Track B: online Steiner Forest audit
- Note on timestamps: earlier LOG headers labelled "~21:20 UTC" were really ~05:20 UTC the next day (the schedule fires
  at ~9:17 pm Pacific). Commits are now made with TZ=America/Los_Angeles so their dates match Sebo's calendar.
- Repo visibility: GitHub API reports this repo as **public** (not private, as the brief says). Flagged to Sebo;
  not changed. Consequence: standard Actions minutes are not billed.
- Top item: tracker read again (Firecrawl, page modified 2026-12-11). Picked Gholami–Hajiaghayi–Hajiaghayi–Jabbarzade,
  arXiv:2610.40569, Lean repo igholami/online-steiner-forest-lean @ 3849d04 (tracker: "not rebuilt or semantically
  certified"). Read Main.lean and all definitions in the statement's closure; statements faithful for positive
  costs and deterministic state-based tie rules (audits/online-steiner-forest-greedy.md). Source grep clean.
- Replay dispatched once: audit-generic.yml run 49712894857 (one job, est. 1–2 h). Result next session.
- Literature: search found no independent assessment (snippets only; not exhaustive).
- Adversarial subagent: no Critical/High; 2 Medium (positive-cost scope, tie-rule overclaim), 7 Low — fixed.
- Status: audit in progress, no verdict. Not related to P vs NP.

## 2026-12-15 ~21:17 Pacific / 2026-12-16 ~05:17 UTC (scheduled) — Track B: online Steiner Forest audit COMPLETE
- Top item. Read replay run 49712894857 (success, 18 min): build 3322 jobs, our axioms check standard on both theorems,
  planted-false control behaves (--fresh exit 1), `leanchecker --fresh` exit 0, nanoda 46,966 decls no errors, nanoda
  control exit 101. Log saved to results/osf-replay-49712894857.log.
- Instance question: a global `canonicalPathSelection` instance exists, so we checked at term level that greedyCost in
  both Main.lean statements uses the quantified `selection`: audits/osf/explicit_instance_check.lean (explicit
  `@greedyCost selection`, proved by the authors' theorems) via audit-generic.yml extra_b64, run 49725448757: elaborated,
  standard axioms, --fresh exit 0, replay repeated identically. Public repo, so the ~40 min of runner time were not billed.
- Adversarial subagent on the verdict: no Critical/High; 3 Medium (wrong graph-vs-metric claim in §3, "compiled by us"
  inference, build-time code trust unrecorded) and 7 Low. All fixed.
- Verdict: confirmed as formally stated (positive costs, deterministic state-based tie rules, graph model; the paper's
  proof was not read). No Lean added to lean/. Not related to P vs NP.

## 2026-12-16 ~21:20 Pacific / 2026-12-17 ~05:20 UTC (scheduled) — Track B: Aaronson–Ambainis Lean audit
- Top item. Repo physical-superintelligence/aaronson-ambainis @ 2a6ceae (Lean/Mathlib v4.33.0) cloned; Conjecture.lean,
  Main.lean, README, problem_statement read. Conjecture 6 wording verified from arXiv:0911.0996v3 PDF (Firecrawl).
- Literature: expert follow-ups already public (exposition arXiv:2611.11626; short proof arXiv:2611.12795), snippets only.
- Our term-level check audits/aa/statement_check.lean (own restatement, independent bit flip) closed by
  `aaronson_ambainis`. Replay audit-generic.yml run 49983196645 (one job ~25 min, public repo): build ok, four theorems
  standard axioms, check elaborated, controls behave, `leanchecker --fresh` exit 0 (15m51s), nanoda "46962 decls ok".
- Adversarial subagent 1 (statement): no Critical; wording-unverified High fixed; check only partly independent (noted).
- Adversarial subagent 2 (verdict): Critical — nanoda decl count (46,962) almost equal to the unrelated OSF audit
  (46,966), export coverage never shown → nanoda not counted; verdict is one-kernel. Added export coverage lines to
  audit-generic.yml and dispatched a rerun (result next session). This may affect earlier audits' nanoda claims.
- Verdict: confirmed as formally stated (Lean kernel); no mathematical check by us. Not related to P vs NP.

## 2026-12-17 ~21:20 Pacific / 2026-12-18 ~05:20 UTC (scheduled) — Track B: AA nanoda coverage
- Top item. Read audit-generic.yml run 49986834996 (success, 34 min; log results/aa-coverage-49986834996.log).
  Export byte-identical to run 49983196645 (292,160,047 bytes, same sha256); COVER counts: each of the four theorem
  names 1, namespace string 48; nanoda "Checked 46962 declarations with no errors", control panics (exit 101).
  OSF export was a different file (297 MB, other sha256, lean4export v4.34.0). So "project absent" is ruled out.
- Adversarial subagent: no Critical, numbers all match logs. High: name-string count can't distinguish the theorem
  record from helper names (`…proof_1`) → wrote tools/export_coverage.py (parses lean4export NDJSON names and
  declaration records; requires a thm/def record per requested full name; tested on a synthetic export incl. the
  helper-only case) and added it to audit-generic.yml. Medium: coincidence argument weak; earlier audits' nanoda
  claims overstated → audit file now says earlier audits' nanoda coverage is UNVERIFIED. All fixes applied.
- Dispatched once: audit-generic.yml run 50232077780 (same AA inputs, one job ~35 min, public repo so not billed);
  result next session.
- AA verdict unchanged: confirmed as formally stated, Lean kernel; nanoda supporting pending record-level check.
- No Lean added to lean/. Not related to P vs NP.

## 2026-12-18 ~21:20 Pacific / 2026-12-19 ~05:20 UTC (scheduled) — Track B: AA nanoda record-level coverage + mutation control
- Top item. Read audit-generic.yml run 50232077780 (success, 32 min; log results/aa-record-50232077780.log): export
  byte-identical to the earlier runs (sha256 7d4c7064…e2a6); "RECORD <name>: thm" for all four theorems, "RECORD
  coverage: OK"; record count 46,962 = nanoda's "Checked 46962 declarations with no errors"; control panics (exit 101).
- Remaining gap: nothing showed nanoda type-checks the target records. Added tools/mutate_export.py (give one audited
  theorem another theorem's proof term, one line changed; nanoda must reject) and a workflow step; dispatched run
  50448531627 (32 min, public repo so not billed).
- Adversarial subagent (on the text, tool and workflow): no Critical; High — "two kernels" overclaim, "count equality =
  processing" overclaim, mutation could be rejected for unrelated reasons (donor term defined after target; levelParams;
  panic message dropped by grep). Medium — no loud failure on a passing control; truncated-file gate; possible defeq types.
  Low — RSS units, placeholder text. Text fixes applied; tool and workflow hardened.
- Run 50448531627 result: nanoda rejected mut.ndjson in its PARSER (src/parser.rs:591, expr index out of range),
  exactly the reviewer's H3a case → mutation control INCONCLUSIVE. Hardened rerun dispatched once: run 50451762586.
- AA verdict unchanged: confirmed as formally stated (Lean kernel); nanoda = pass with record-level coverage, not yet
  a confirmed second kernel. No Lean added to lean/. Not related to P vs NP.

## 2026-12-19 ~21:20 Pacific / 2026-12-20 ~05:20 UTC (scheduled) — Track B: AA nanoda mutation control read
- Top item. Read audit-generic.yml run 50451762586 (success; job 28 min 31 s; log results/aa-mutation-50451762586.log).
  Export byte-identical (sha256 7d4c7064…e2a6); RECORD coverage OK. First ordering refused as designed (donor after
  target); swapped: `aaronson_ambainis_explicit` given `aaronson_ambainis`'s proof term, 1 line differing. nanoda main
  "Checked 46962 declarations with no errors" exit 0; NegA control and mutant both panic at src/tc.rs:1006:71
  "assertion failed: self.def_eq(u, v)" exit 101 — type checker, not parser. Checked in nanoda source @7aa17cf:
  line 1006 is assert_def_eq; callers are the declaration value-vs-type check and inference arg checks.
- AA audit upgraded: two kernels with shared inputs (nanoda mutation-tested on `_explicit`; other three theorems by the
  shared code path). lean4export trusted; no backtrace, so the failing declaration is not named.
- Adversarial subagent: no Critical; High — timing argument invalid (threads continue after a panic), run duration
  misquoted; Medium — "second kernel" scope, nanoda can unfold theorem values (caveat real), §6 date retroactive; Low —
  single run, thread not tied to declaration. All fixed. Workflow: mut nanoda run now 1 thread + RUST_BACKTRACE=1.
- No dispatch this session; no Lean added to lean/. Not related to P vs NP.

## 2026-12-20 ~21:21 Pacific / 2026-12-21 ~05:21 UTC (scheduled) — Track B: OSF nanoda coverage rerun
- Top non-blocked item (OpenAI VP≠VNP still blocked on the Actions reset; RR rebuild waits for Sebo). Dispatched once:
  audit-generic.yml run 50734639256 with the 2026-12-16 OSF inputs (one job, 16 min, public repo so not billed).
  Log: results/osf-coverage-50734639256.log.
- Result: 3322 jobs, standard axioms, --fresh exit 0, controls behave; export byte-identical to 2026-12-16 (sha256
  13c7fdd0…0a4b); RECORD coverage OK (46,966 records = nanoda's count); nanoda main passes; mutation of `lower_bound`
  (last export line) with `upper_bound`'s proof → panic tc.rs:1006 def_eq, exit 101. audits/online-steiner-forest-greedy.md
  §4a: OSF nanoda claim now verified with record-level + mutation coverage (shared inputs, lean4export trusted).
- Tool: mutate_export.py `auto` donor (nearest earlier thm, same levelParams, different type) + workflow "muta" step
  so the headline theorem itself gets mutated. Synthetic tests pass. Reviewer 1 (tool): no Critical; High — non-zero exit
  ≠ pass; Medium — defeq-donor false alarm, silent skip; Low — None names. Fixed: verdict wording, "NOT RUN" line,
  unresolved names skipped; defeq risk documented in NEXT.
- Reviewer 2 (§4a vs log): all numbers match; High — "no infer frame in backtrace" invalid under LTO inlining →
  replaced by the argument that the donor term already type-checked, so only the tc.rs:92 comparison can fail;
  Medium — ordering assumption (IndexMap = file order) now stated; Lows fixed.
- No Lean added to lean/. Not related to P vs NP.

## 2026-12-21 ~21:21 Pacific / 2026-12-22 ~05:21 UTC (scheduled) — Track B: ED nanoda coverage rerun
- Top non-blocked item (ED next in the coverage reruns). audit-generic.yml does not fit ED (Robin's file is copied into
  openai/math), so wrote audit-element-distinctness-nanoda-v2.yml: v1's pins + export_coverage.py + pair and `auto`
  mutation controls. Dispatched once: run 50980391477 (one job, ~30 min, public repo so not billed). Log:
  results/ed-coverage-50980391477.log.
- Result: export byte-identical to Robin's (e5390fa9…7d04); RECORD coverage OK for all five names, 45,579 records =
  nanoda "Checked 45579 declarations with no errors"; NegA rejected (tc.rs:1006 def_eq, exit 101). Pair mutation ran
  swapped (`tagged_hard`, the last export line, given `circuit_lower`'s proof) → rejected at tc.rs:1006, clean.
  Headline `auto` mutation (`circuit_lower` given `circuit_dnet`'s proof) → rejected at the same site.
- Reviewer 1 (workflow, during the run): no Critical; High — no gating, swapped pair mutates the donor, defeq donors /
  no timeout. Fixed after dispatch (GATE block, 30-min cap, anchored grep; commit 837f9eb).
- Reviewer 2 (audit text vs log): all numbers match; High — my proof-irrelevance argument for attributing the headline
  rejection to `circuit_lower` is unsound (a later declaration could delta-unfold the mutated proof, e.g. a recursor on
  its Nat.le proof). Text corrected: headline attribution pending; workflow now adds `mutt` (muta truncated after the
  target line) for the next run. Medium/Low fixes applied (scope: 2 of 5 theorems mutation-tested).
- ED verdict unchanged (confirmed as formally stated, two kernels, shared inputs). No Lean added to lean/. Not related
  to P vs NP (element distinctness is in P).

## 2026-12-22 ~21:20 Pacific / 2026-12-23 ~05:20 UTC (scheduled) — Track B: ED headline mutation attribution (`mutt`)
- Top item. Before dispatch added `maint` (the truncated prefix, unmutated) as a positive control, so a `mutt` rejection
  can only come from the one changed line (commit 5ea7289). Dispatched once: run 51255474740 (one job, ~30 min, public
  repo so not billed). Log: results/ed-mutt-51255474740.log.
- Result: export byte-identical to Robin's; RECORD coverage OK; main 45,579 ok; NegA rejected; maint "Checked 45551
  declarations with no errors" exit 0; mutt (muta cut after `circuit_lower`, line 8,739,404) panics at
  tc.rs:1006:71 "assertion failed: self.def_eq(u, v)", frame check_declar, exit 101; mut/muta rejected likewise.
  → headline attribution shown, conditional on export dependency order (not mechanically checked) and our reading of tc.rs:1006.
- Ported mutt/maint/GATE to audit-generic.yml. Reviewer 1 (workflows): no Critical; High — missing headline controls
  didn't fail the generic gate; theorem name used as a regex. Medium — panic-site grep loose (backtrace frame or
  tc.rs:10060 could match), order unchecked, diff line not gated. All fixed: new tools/prefix_check.py (TARGET_LINE,
  no earlier const ref to the target, one declaration record with the name, prefix record count; synthetic tests
  pass), exact `panicked at src/tc.rs:1006:N:` + next-line message match, diff and maint-count gates (bash gate
  simulated on good + 4 bad cases). Not yet run in Actions.
- Reviewer 2 (audit text vs log): no Critical/High, all numbers match. Medium — attribution stated as achieved while
  (a) unchecked; dropped "needs expert review"; changes understated. Low — inferred vs logged, maint 2 threads vs mutt 1
  (now 1 thread for maint too). All fixed in the text.
- ED verdict unchanged (confirmed as formally stated, two kernels, shared inputs). No Lean added to lean/. Not related
  to P vs NP (element distinctness is in P).

## 2026-12-23 ~21:21 Pacific / 2026-12-24 ~05:21 UTC (scheduled) — Track B: ED prefix check (first run of prefix_check.py + tightened GATE)
- Top item. add_repo tool not available in this session; used the existing clone (push worked as before). Dispatched
  once: audit-element-distinctness-nanoda-v2.yml run 51517009231 at d0f9d3b (one job, ~31 min, public repo so not
  billed). Log: results/ed-prefix-51517009231.log.
- Result: export byte-identical to Robin's; RECORD coverage OK; main 45,579 ok; neg rejected. prefix_check.py: one `thm`
  record named `circuit_lower` (line 8,739,404), 83,730 const refs scanned before it, 0 refer to it, PREFIX_DECLS 45,551.
  GATE: prefix OK, diff only line 8739404, maint 45,551 = 45,551, mut/muta/mutt REJECTED at tc.rs:1006 def_eq; job passed.
  → audits/element-distinctness-superlinear.md: headline attribution no longer conditional on (a)/(b); still rests on
  (c) our reading of tc.rs:1006, prefix_check.py's correctness, lean4export trusted.
- Reviewer (separate subagent): no Critical/High; all numbers match the log. Medium — count equality is a calibrated
  size check (same convention as export_coverage), not set identity, and not needed for attribution; Low — only
  `const` refs scanned (other name fields cannot unfold a theorem's proof), backtrace does not name the declaration.
  Wording fixed accordingly. Reviewer also checked the uncommitted gate edit: no bug (step uses set +e).
- Cosmetic fix: ED v2 GATE block wrapped in `{ ... } > gate.txt` so every GATE line lands in nanoda_all.txt (not yet run).
- ED verdict unchanged (confirmed as formally stated, two kernels, shared inputs). No Lean added to lean/. Not related
  to P vs NP (element distinctness is in P).

## 2026-12-24 ~21:21 Pacific / 2026-12-25 ~05:21 UTC (scheduled) — Track B: UGC nanoda coverage rerun dispatched
- Top item (coverage reruns; UGC next after ED). add_repo tool not available; used the existing clone. Confirmed the
  repo is public (`gh api` visibility: public), so Actions on standard runners is not billed; one job, ~3.5 h.
- audit-generic.yml fits UGC as is (subdir lean, Lean 4.34.1, no pre_build). lean4export pinned to 076e8e5 via
  lean4export_ref (no v4.34.1 tag). Added extra_b64 (results/ugc-cov-extra.lean): STMTCONST provenance of every
  constant in theorem11's type + pp.all, aimed at the "instances not term-compared" caveat (it is NOT a term-level
  equality check with the challenge).
- Pre-dispatch reviewer (separate subagent, checked v4.34.1 core source): no blocking issue; Medium — provenance does
  not rule out a different Mathlib instance being selected via global attribute/priority changes; Low–Medium — a
  third-party `Mathlib.*` module name would pass. Comment narrowed; Medium addressed by an offline grep of the 478
  UniqueGames files at 231fff3 (no `attribute [-…]`, no non-local priority instances, no top-level set_option, no
  scoped instances; four global `attribute [instance]` on solution defs, which STMTCONST would expose if used).
- Dispatched once: run 51731802351. Result next session (audits/unique-games-theorem.md §2b). Verdict unchanged
  until then. No Lean added to lean/. Not related to P vs NP (UGC hardness says nothing about P = NP).
- 2026-12-24 ~21:50 Pacific (Sebo, live: "run smth again", asked for a full checkpoint): VP≠VNP replay unblocked and
  dispatched (run 51735554278, audit-generic.yml, pre_build `lake update`, statement-copy extra). The "blocked on billing"
  note dated from 2026-12-11; the repo has been public since at least 2026-12-15, so runs are free. Correction: the
  UGC pre-dispatch reviewer's "no post_update hook at 231fff3" is wrong (there is one; not needed for UGC). Checkpoint
  written as a doc for Sebo (status, goals, what needs changing, how he can help).

## 2026-12-25 ~21:21 Pacific / 2026-12-26 ~05:21 UTC (scheduled) — Track B: UGC coverage + VP≠VNP replay results read
- add_repo tool not available; used the existing clone (was on a detached HEAD; reset to origin/main). Push worked.
- UGC run 51731802351 (passed, 1 h 18 min; log results/ugc-cov-51731802351.log): lean4export pin 076e8e5 used; export
  byte-identical to the first run; RECORD coverage OK; 71,042 = nanoda count; NegA rejected; headline muta/mutt rejected at
  tc.rs:1006 def_eq (theorem11 is the last export line, so mutt = muta); maint 71,042 = prefix count; GATE all pass.
  STMTCONST: 20 constants in theorem11's type, modules Init/Mathlib/OAI.Computability.UniqueGames.Model only. Blobless fetch of
  mathlib4 at d13f23b: all 4 Mathlib modules exist and declare the constants (Real moved to Mathlib.Basic.Real.Basic; old
  path deprecated 2026-08-27). Verdict unchanged (confirmed as formally stated), coverage caveat narrowed (audit §2b result).
- VP≠VNP run 51735554278 (cancelled by the 355-min job limit; log results/vpvnp-replay-51735554278.log): `lake update`
  changed nothing in the manifest; build OK (2 h 38 min); axioms standard; statement copy accepted by `exact`; planted-false
  control OK; `leanchecker --fresh` exit 0 (2 h 35 min); nanoda main "Checked 134244 declarations with no errors", NegA
  rejected; job cancelled 3.4 min into the headline mutation (muta), so no GATE lines.
  → audits/openai-vp-vnp.md: Lean kernel confirmed as formally stated; second kernel pass recorded, headline control pending.
- Reviewer (separate subagent): High — my "~23 min in muta" was wrong (prefix_check took most of it; muta ran 3.4 min) and
  the donor diagnosis unsupported; High — "confirmed by two kernels / nanoda control-validated" premature; Medium — statement
  copy was elaborated in the solution's environment (instance residual), skip_fresh precondition unenforced and a failing
  --fresh did not fail the step; Low — Init vs Mathlib wording, STMTCONST covers top-level constants only. All fixed in text.
- Tooling: audit-generic.yml `skip_fresh` input (numeric id of an earlier run with the same inputs that passed --fresh;
  passed via env), --fresh failure now fails the step; mutate_export.py `auto` skips donors with the target's final name
  component (precaution against defeq restatement donors; synthetic test passes).
- Dispatched once: VP≠VNP controls-only rerun 51903026105 (public repo, not billed; ~1.5–2 h). 11 inputs accepted by GitHub.
- No Lean added to lean/. Neither result bears on P vs NP (UGC hardness and VP≠VNP do not imply P≠NP).

## 2026-12-26 ~21:21 Pacific / 2026-12-27 ~05:21 UTC (scheduled) — Track B: VP≠VNP headline controls read; Goel coverage dispatched
- add_repo tool not available; used the existing clone (detached HEAD; reset to origin/main). Push worked.
- VP≠VNP run 51903026105 (success, 1 h 18 min; log results/vpvnp-controls-51903026105.log): cache restored from the
  51735554278 build; `--fresh` SKIPPED by design (passed in 51735554278 with the same inputs; reviewer diffed both logs:
  same repo/commit/targets/theorems/extra, nanoda 7aa17cf, lean4export 076e8e5; workflow differs only in the skip_fresh block).
  Export byte-identical (81ece3a7…c1e6ff); RECORD OK; nanoda main 134,244 ok; NegA rejected. Auto donor skipped
  OAI.Computability.VPVNP.vp_ne_vnp (the new precaution), used separation_lower_bound (different type id). prefix_check
  OK (274,899 refs, 0 to target). muta and mutt REJECTED at tc.rs:1006 def_eq (only nanoda_lib frame check_declar);
  maint 134,244 = PREFIX_DECLS; no GATE failure.
  → audits/openai-vp-vnp.md verdict: confirmed as formally stated by two kernels with shared inputs (Lean kernel + nanoda);
  the mathematical claim remains a candidate for expert review; caveats (shared elaborator/export, instance residual of
  the statement copy, border bound not formalized, definitions reading reviewed once).
- Reviewer (separate subagent): no Critical/High; all numbers match the log; GATE logic enforces what the text says.
  Medium — add "candidate for expert review" wording; say run 51735554278 was later cancelled (its --fresh exit 0 stands).
  Low — cite job metadata for timings/conclusion; maint = main here (target is last line). All fixed.
- Dispatched once: Goel coverage rerun 52062589218 (audit-generic.yml, same inputs as 48441789876; public repo, not billed;
  ~20–35 min). Result next session.
- No Lean added to lean/. Not P vs NP: VP≠VNP is Valiant's algebraic analogue; no implication to P≠NP is used or claimed.

## 2026-12-27 ~21:21 Pacific / 2026-12-28 ~05:21 UTC (scheduled) — Track B: Goel coverage read; TC0 coverage dispatched
- add_repo tool not available; used the existing clone (on main, up to date). Push result below.
- Goel run 52062589218 (success, 12 min 11 s; log results/goel-cov-52062589218.log): same repo/commit/subdir/theorems/nanoda/
  lean4export as 48441789876 (reviewer diffed both logs). Export SHA-256 8bfc62b7…cde7063, byte-identical to the first run
  (re-read its log). 35 standard AXIOMS lines; --fresh exit 0 (4 min 12 s); NegImportA control OK; RECORD OK 35/35;
  nanoda main 46,287 ok; NegA rejected. Headline cor_1_a26_implies_H at line 1,387,801 of 6,471,862 (auto donor
  ExactMatching.Beyond._proof_1, earlier, different type); prefix_check OK; maint 17,705 = PREFIX_DECLS; mutt and muta rejected
  at tc.rs:1006 def_eq; mut (after a donor-order swap) rejected; GATE all OK. → audits/goel-exact-matching.md §4c. Verdict
  unchanged (confirmed as formally stated; headline conditional on A26; mathematics a candidate for expert review).
- Reviewer (separate subagent): no Critical/High; all numbers match. Medium — the "no infer frame" backtrace argument is weak
  (inlining); replaced by the prefix argument. Medium — "demonstrably type-checks" overstated; reworded. Low — GATE wording,
  mut swap, timing source, gate checks one line not one field (queued as tooling), "46,286 non-headline records". All fixed.
- Dispatched once: TC0 coverage rerun 52231378403 (audit-generic.yml, headline thm_main_strong_depth placed first; public repo,
  not billed; ~3–3.5 h). Result next session.
- No Lean added to lean/. Not P vs NP: Goel's result is about Exact Matching derandomization, conditional on VP≠VNP.

## 2026-12-28 ~21:21 Pacific / 2026-12-29 ~05:21 UTC (scheduled) — Track B: TC0 coverage read; Cruz coverage dispatched
- add_repo tool not available; used the existing clone (on main, up to date). Push result below.
- TC0 run 52231378403 (success, 1 h 32 min; log results/tc0-cov-52231378403.log): cf28672, Lean 4.35.0, cache miss, build 38 min 44 s;
  axioms standard (= §3); NegImportA controls OK; `--fresh` exit 0 (31 min 19 s); export 1,081,041,928 bytes sha256 4d3b6e5d…2913
  (differs from the first run's 5a7d20d7…359f, not diffed, unexplained; record count the same, 76,943 = nanoda "Checked 76943");
  RECORD OK 21/21; NegA rejected; pairwise mut refused by the tool (donor order / levelParams), optional. Headline thm_main_strong_depth
  (auto donor TC0SubExp.mainTheorem_width_depth, earlier, different type) at line 11,105,185 of 20,125,174; prefix_check 0 refs to target;
  maint 57,182 = PREFIX_DECLS; mutt and muta rejected at tc.rs:1006 def_eq; GATE passed. → audits/tc0-frege.md §3c. Verdict unchanged
  (confirmed as formally stated, size caveats; mathematics a candidate for expert review).
- Reviewer (separate subagent): no Critical/High; all numbers match the log; attribution reasoning and type-id order checked against
  mutate_export.py. Medium — source-scan "same as §3" wrong (12 `axiom`-line hits with this regex vs 2), theorem-order claim uncited.
  Low — GATE text looked like a quote, "step passed" inferred, lean4export hash not in §3, job conclusion from gh metadata. All fixed.
- Dispatched once: Cruz coverage rerun 52456169802 (audit-generic.yml, headline ntime_subset_dspace_sqrtLog_general first; public repo,
  not billed; ~1 h). Result next session.
- No Lean added to lean/. Not P vs NP: TC0-Frege refutation upper bounds do not bear on NP vs coNP or P vs NP.

## 2026-12-29 ~21:21 Pacific / 2026-12-30 ~05:21 UTC (scheduled) — Track B: Cruz coverage read; lean4export pin finding
- add_repo tool not available; used the existing clone (detached HEAD; reset to origin/main). Push succeeded (0fd688b and this entry).
- Cruz run 52456169802 (success, ~44 min; log results/cruz-cov-52456169802.log): f2cdebc, Lean 4.36.0-rc2, cache miss, build 15 min;
  axioms standard for all 11; NegImportA controls OK; `--fresh` exit 0 (14 min 36 s); export 356,778,480 bytes sha256 19950dde…e15e
  (first run daee995e…0757; not byte-identical); RECORD OK 11/11, 39,117 records = nanoda "Checked 39117" (also 39,117 in the first
  run); NegA rejected. Headline ntime_subset_dspace_sqrtLog_general (auto donor generalSimulation, earlier, different type) at line
  5,750,132 of 6,805,580; prefix_check 0 refs to target; maint 35,086 = PREFIX_DECLS; mutt/muta rejected at tc.rs:1006 def_eq; pairwise
  mut (swapped) rejected; GATE OK. → audits/cruz-ntime-dspace.md §4c. Verdict unchanged (confirmed as formally stated; mathematics a
  candidate for expert review).
- Reviewer (separate subagent): High — my "tag resolved to different commits" was wrong: tag v4.36.0-rc2 does not exist upstream
  (both logs: `couldn't find remote ref`; ls-remote shows only v4.36.0-rc1), so both runs used lean4export master at their dates
  (26cd00e9, cd26dd8c = current HEAD). I verified this; §4's "at tag v4.36.0-rc2" corrected. Other saved logs show no fallback.
  Medium — "only change" overclaimed (label, workflow, lean4export also differ); "record count same in both runs" ambiguous. Low —
  maint wording, donor value id, determinism assumption, "candidate for expert review" in verdict. All fixed.
- Tooling: audit-generic.yml lean4export fallback now prints "LEAN4EXPORT TAG NOT FOUND … UNPINNED" (not yet run).
- Not dispatched this session: Ni needs a fit check first (own bootstrap script; see NEXT.md).
- No Lean added to lean/. Not P vs NP: NTIME[n] ⊊ DSPACE[n] is a time–space result and does not bear on P vs NP.

## 2026-12-30 ~21:21 Pacific / 2026-12-31 ~05:21 UTC (scheduled) — Track B: Ni coverage fit check; new workflow; dispatched
- add_repo tool not available; used the existing clone (on main, up to date). Push succeeded (35b9381 and this entry).
- Fit check: audit-generic.yml does not fit Ni. The Lake project (external/eth-work) is assembled by the project's
  scripts/bootstrap.py; generic cd's into SUBDIR (source scan, lean4export step) before its pre_build hook runs, and with
  SUBDIR=. there is no lakefile and pre_build's `bash -c` cannot change directory for later steps.
- NEXT.md's lean4export SHA was truncated (38 hex). Full SHA from the first run's log (now saved as
  results/ni-first-48458170817.log): 26cd00e9c7aee06dffe313226ada0edafb58a717 (lean4export master, 2026-11-30).
- New .github/workflows/audit-ni-primes-coverage.yml: audit-ni-primes.yml + generic coverage block (record coverage, pairwise
  mut, and muta/prefix_check/maint/mutt for EACH of the three endpoints), lean4export pinned with no fallback, export hash
  compared with the first run (informational), field-level GATE check (target record differs only in thm.value; tested on
  synthetic records), "has local changes" counted instead of filtered, pin report after the build, --fresh and planted-false
  exits gated, 16 GB swap.
- Reviewer (separate subagent, ran a stubbed end-to-end test of the last step): no Critical. High — untrusted project code runs
  on the same VM as nanoda/tools (applies to all our audit workflows; queued in NEXT as a two-job hardening). Medium — export exit
  and hash not gated (exit now gated, hash stated informational); prefix_check memory ~17x export → swap added. Low — neg/mut not
  checked for a clean rejection, maint no timeout, planted-false exits not gated, persist-credentials. All fixed except the High.
- Dispatched once: run 52908890558 (public repo, standard runner, not billed; est. 2.5–4 h). At ~6 min: lean4export pinned build
  OK, bootstrap running. Result next session.
- No Lean added to lean/. Not P vs NP: the Ni result is about prime-counting algorithms, not circuit lower bounds.

## 2026-12-31 ~21:21 Pacific / 2027-01-01 ~05:21 UTC (scheduled) — Track B: Ni coverage run read; void control explained; rerun dispatched
- add_repo tool not available; used the existing clone (on main, up to date). Push succeeded (a499b64 and this entry).
- Ni run 52908890558: status failure, ~1 h 24 min (log results/ni-cov-52908890558.log). lean4export at the pinned full SHA;
  'has local changes' 0 (build) and 0 (--fresh); pin report after build clean, Mathlib file hashes = Step 5; axioms standard;
  --fresh AuditNi exit 0; export byte-identical to the first run (e2e01958…7356); RECORD OK; nanoda main 80,915 ok; neg and
  pairwise mut rejected. primeSum and primeFinding: prefix OK, muta/mutt rejected at tc.rs:1006, maint passed.
  primeCounting: muta/mutt ACCEPTED → GATE FAILED.
- Cause (source Solution.lean @febd5a59 read today): `primeCounting_time := PrimeCountMachine.primeCounting_TM_all_inputs`,
  and that constant was the auto donor, so the "mutation" was still a valid proof. Control defect, not a kernel/artifact finding.
- Fix: tools/mutate_export.py auto mode skips the donor when the target's proof term is that bare constant (mdata stripped);
  synthetic tests both ways. → audits/ni-prime-counting.md §6. Verdict unchanged (confirmed as formally stated).
- Reviewer (separate subagent): High — my first fix (skip every constant referenced in the proof) would also have voided the
  two working donors (sumPrimes_eq, primeFinding_TM_all_inputs) → narrowed to the bare-constant case. Medium — "delta-equal"
  was the wrong mechanism (it is def-eq types + proof irrelevance); DAG memory untested at scale (gone with the narrow fix);
  unknown expr kinds (gone). Low — mut-rejection wording, stale status header, trusted item (c). All fixed. All numbers
  in §6 verified against the log.
- Dispatched once: run 53094556670 (public repo, not billed; est. ~1.5 h). Result next session.
- No Lean added to lean/. Not P vs NP: the Ni result is about prime-counting algorithms.

## 2027-01-01 ~21:21 Pacific / 2027-01-02 ~05:21 UTC (scheduled) — Track B: Ni rerun read; primeCounting control now valid
- add_repo tool not available; used the existing clone (detached HEAD; reset to origin/main). Push succeeded (0fd688b and this entry).
- Ni run 53094556670 (success, 05:28–06:53 UTC; log results/ni-cov-53094556670.log): pins as before, 'has local changes' 0/0,
  pin report clean, Mathlib file hashes = run 52908890558; axioms standard; --fresh exit 0 (28 min 45 s); export byte-identical
  (e2e01958…7356, third time); RECORD OK; nanoda 80,915; neg and pairwise mut rejected. primeCounting: "bare constant: yes",
  skipped primeCounting_TM_all_inputs, donor PrimeAlgorithm.PrimeCountMachine.primeCounting_TM; muta/mutt rejected at tc.rs:1006,
  maint 79,580 = prefix. primeSum/primeFinding unchanged and rejected. GATE: ALL OK. Every pre-run expectation in NEXT.md met.
  → audits/ni-prime-counting.md §6b. Verdict unchanged: confirmed as formally stated (mathematics still a candidate for expert review).
- Reviewer (separate subagent): no Critical/High; all numbers verified. Medium — my "log does not print the donor's kind" was
  wrong (auto mode only takes thm records; verified in mutate_export.py:57); verdict said "80,915 records" (they are declarations;
  export has 12.9 M lines) and "confined to the prefix" was misleading. Low — full names, KiB vs GB, "third time" basis,
  MainResults sha, GATE can print ALL OK without the optional mut control (queued in NEXT). All fixed.
- No workflow dispatched (0 minutes). No Lean added to lean/. Not P vs NP: the Ni result is about prime-counting algorithms.
