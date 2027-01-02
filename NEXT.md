# Task queue (do the top unchecked item)

- [x] DONE 2026-12-07: nanoda passed (45,579 decls), export byte-identical to Robin's. Second kernel for the element-distinctness closure: build nanoda (github.com/ammkrn/nanoda_lib)
      and lean4export in Actions (same pinned commits as audit-element-distinctness-v2.yml), export the
      closure of `ListDistinctExposition.circuit_lower`, run nanoda with permitted axioms
      [propext, Classical.choice, Quot.sound] plus a negative control. Removes the shared-kernel caveat.
- [x] Edge-function forests audit — COMPLETE 2026-12-07: confirmed (Lean replay + SAT on 72 forests).
- [x] Unique Games theorem audit — COMPLETE 2026-12-09 UTC: confirmed as formally stated by Lean kernel
      (--fresh, 37 min) and nanoda (71,042 decls); defs byte-identical to challenge by diff
      (audits/unique-games-theorem.md). Optional low-priority follow-up: term-level check of theorem11's
      type vs the challenge (`set_option pp.all true` or run Comparator at 231fff3) — needs a 2.5 h rebuild.
- [x] TC0-Frege audit (Uezato–Sonoda) — COMPLETE 2026-12-09: confirmed by Lean --fresh + nanoda (76,943 decls); size caveats.
- [x] Goel Exact Matching audit — COMPLETE 2026-12-10: confirmed as formally stated (Lean --fresh + nanoda
      46,287 decls); headline conditional on A26 (VP≠VNP); TM time not formalized.
- [x] Ding 2CNF — triaged, deferred (audits/ding-2cnf-constant-derivatives.md).
- [x] Cruz NTIME⊊DSPACE audit — COMPLETE 2026-12-10: confirmed as formally stated (Lean --fresh 14 min,
      nanoda 39,117 decls, standard axioms). Optional: run Comparator incl. the author's Wrong controls.
- [x] DONE 2026-12-11 (TC0 public commit cf28672: "okay", 2 h 48 min; recorded in audits/tc0-frege.md §3b).
      NEW TOOL audit-comparator.yml (`lake comparator --paranoid`: statement match + 6 kernels incl. lean4lean,
      nanoda, con-leche, con-ron; plus negative-control configs that must be rejected). Dispatched 2026-12-10
      ~02:20 UTC for Cruz (2 pass + 4 controls), Goel (1 pass), TC0 public commit cf28672 (closes the
      "authors checked 92cd523, not the public commit" caveat). Read logs; add results to each audit file.
      Only works for Lean >= v4.35.0 projects (not UGC 4.34.1).
      2026-12-10 05:40 UTC: Cruz + Goel results recorded; TC0 run 48462704157 still in "Configs that must
      PASS" after 2 h 25 min (earlier TC0 attempt 48451385926 failed with ENOSPC). Next session: read its
      log and record in audits/tc0-frege.md (check negative controls too).
- [x] Ni prime counting/sum/finding audit — COMPLETE 2026-12-10: confirmed as formally stated (Lean --fresh
      27 min + nanoda 80,915 decls, controls rejected, pin check clean). audits/ni-prime-counting.md.
      Optional hardening for future runs: stop filtering lake's "has local changes" lines in audit workflows
      (print them instead), and run the pin check after the build, not only after bootstrap.
- [x] VP≠VNP controls-only rerun 51903026105 read 2026-12-26 Pacific: success; export byte-identical (81ece3a7…c1e6ff);
      auto donor skipped OAI.Computability.VPVNP.vp_ne_vnp, used separation_lower_bound; prefix OK; muta/mutt REJECTED at
      tc.rs:1006 def_eq; maint 134,244 = 134,244 → audits/openai-vp-vnp.md: confirmed as formally stated by two kernels
      (shared inputs). Reviewer: no Critical/High; Medium/Low wording fixes applied.
- [x] Goel coverage rerun 52062589218 read 2026-12-27 Pacific: success (12 min); export byte-identical (8bfc62b7…7063);
      RECORD OK 35/35; 46,287 = nanoda; --fresh exit 0; headline cor_1_a26_implies_H at line 1,387,801/6,471,862, prefix
      17,705 records: maint pass, mutt/muta rejected at tc.rs:1006 def_eq; GATE all OK → audits/goel-exact-matching.md §4c.
      Reviewer: no Critical/High; Medium/Low wording fixes applied.
- [x] TC0 coverage rerun 52231378403 read 2026-12-28 Pacific: success (1 h 32 min; no ENOSPC); export 4d3b6e5d…2913 (differs from
      §3's 5a7d20d7…359f, record count same 76,943 = nanoda); RECORD OK 21/21; --fresh exit 0 (31 min); headline thm_main_strong_depth
      at line 11,105,185/20,125,174, prefix 57,182: maint pass, mutt/muta rejected at tc.rs:1006 def_eq; GATE OK → audits/tc0-frege.md §3c.
      Reviewer: no Critical/High; Medium/Low fixes applied.
- [x] Cruz coverage rerun 52456169802 read 2026-12-29 Pacific: success (44 min); RECORD OK 11/11; nanoda 39,117 (= RECORD scan);
      --fresh exit 0 (14 min 36 s); headline at line 5,750,132/6,805,580, prefix 35,086: maint pass, mutt/muta rejected at tc.rs:1006
      def_eq; GATE OK → audits/cruz-ntime-dspace.md §4c. Reviewer High (verified): lean4export tag v4.36.0-rc2 does NOT exist
      upstream; both Cruz runs silently used master (26cd00e9 on 12-10, cd26dd8c on 12-28) → export not byte-identical. §4 corrected;
      audit-generic.yml now prints "LEAN4EXPORT TAG NOT FOUND" on fallback (not yet run).
- [x] Ni coverage rerun fit check DONE 2026-12-30 Pacific: audit-generic.yml does NOT fit (Lake project external/eth-work exists
      only after scripts/bootstrap.py; generic cd's into SUBDIR before pre_build; root has no lakefile). New
      audit-ni-primes-coverage.yml = Ni workflow + ported coverage block, lean4export pinned to 26cd00e9c7aee06dffe313226ada0edafb58a717
      (full SHA; NEXT.md had a truncated one), headline controls for ALL THREE endpoints, field-level GATE check, pin report after build.
      Reviewed (no Critical; fixes applied). Dispatched once (run id in LOG).
- [x] Ni coverage run 52908890558 read 2027-01-01 UTC: GATE FAILED only because primeCounting's auto donor was the constant
      its proof is (void control); tool fixed; audit §6.
- [x] Ni rerun 53094556670 read 2027-01-01 Pacific: success, GATE: ALL OK. primeCounting "bare constant: yes", skipped
      primeCounting_TM_all_inputs, donor PrimeCountMachine.primeCounting_TM (thm); muta/mutt rejected at tc.rs:1006, maint 79,580;
      other two donors unchanged and rejected; export byte-identical (3rd time) → audits/ni-prime-counting.md §6b. Reviewer: no
      Critical/High; Medium/Low fixes applied. Ni audit coverage work is finished.
- [ ] **TOP:** Tooling (reviewer Low, 2027-01-01): in audit-ni-primes-coverage.yml and audit-generic.yml make the pairwise `mut`
      control either required or reported as "GATE mut: SKIPPED" in the final line (now "GATE: ALL OK" can print without it);
      guard the maint gate against empty MC/PD. Local edit + synthetic test only; no dispatch needed.
- [ ] Hardening (reviewer High, 2026-12-30; applies to every audit workflow, a caveat already implicit in "trusted"): untrusted
      project code runs on the same VM (with sudo) as nanoda and our tools, so it could in principle tamper with the verdict.
      Fix: upload the export as an artifact; a second job on a fresh VM builds nanoda, checks the export hash, runs all controls.
- [ ] Tooling (reviewer Low, 2026-12-27): GATE diff should also check that only the `value` field of the target line changed
      (mutate_export.py rewrites the line via json.dumps). DONE in audit-ni-primes-coverage.yml 2026-12-30; still to port to audit-generic.yml.
- [x] Nag TR26-167 triage DONE 2026-12-12 (audits/nag-near-cubic-wires.md): Lean artifact (devnag/near-cubic-wires
      a17f32b) proves only the fixed-advantage version, conditional on 9 assumed published results; needs ≥96 GB RAM,
      so **Lean replay is infeasible for us even after the Actions reset — do not queue it**. Definitions read as
      faithful; H4 (expander) and H5 (Rosser–Schoenfeld) pass numeric transcription checks. Optional low-priority
      reading: compare the H8 binding (CLW20 Thm 1.13, "Informal" in source) with CLW20 Thm 4.6.
- [x] Track A OP3 (Karp–Lipton for P^NP) barrier + literature check DONE 2026-12-13 (ideas/07): deprioritized —
      Hirsch–Volkovich arXiv:2611.16096 (Nov 2026) is the frontier; "lower bounds for OM remain open".
- [x] DONE 2026-12-13 (scheduled): tracker read via Firecrawl (saved list of cs records in LOG). Picked Rudich–Rousseau
      3×3 ≥22 → found Tomar arXiv:2610.11823 "rank = 23" supersedes it. audits/rank-3x3-matmul-f2.md: statements read
      as faithful, Wang's 496 class counts independently recomputed (match); no proof verdict (RR zip unobtainable,
      Tomar needs ~530k vCPU-h). Reviewed by subagent, fixes applied.
- [ ] **QUEUED for after the Actions reset, only if Sebo wants it:** RR rebuild in one job (≈240+ of 2,000 minutes;
      download lb22_zenodo.zip inside the runner) + #print axioms + read layer 01/02/04 Defs/Theorems (~1,000 lines);
      also diff RR's defs against Tomar's port (FullTable.*). See audits/rank-3x3-matmul-f2.md §7.
- [x] Track A Tell OP1 (SYM circuits) barrier + literature check DONE 2026-12-14 (ideas/08): deprioritized. Lemma L1
      (SYM circuit, w wires → B2 circuit ≤ 16w gates; finite check sym_to_b2.py) puts OP1-NP inside the superlinear
      B2 lower bound problem. Barrier check incomplete (algebrization, natural proofs, Wilson oracle unverified).
- [x] Online Steiner Forest audit COMPLETE 2026-12-16 UTC: confirmed as formally stated (runs 49712894857, 49725448757;
      term-level explicit-instance check). Optional: fix audit-generic.yml cache-save path ('./' pattern rejected).
- [x] AA coverage rerun 49986834996 read 2026-12-17 Pacific: COVER lines all ≥ 1 (names present), export byte-identical
      to the first run, nanoda 46,962 ok. Reviewer: name strings don't prove the theorem records were exported →
      added tools/export_coverage.py (record-level) to audit-generic.yml.
- [x] AA record-level rerun 50232077780 read 2026-12-18 Pacific: "RECORD coverage: OK" (all four `thm` records), record
      count 46,962 = nanoda's count. Reviewer: still doesn't show nanoda checks the target values → added
      tools/mutate_export.py (targeted mutation control) to audit-generic.yml.
- [x] AA mutation-control run 50448531627 read 2026-12-18 Pacific: INCONCLUSIVE — nanoda rejected in the parser
      (donor proof-term id defined after the target record), not in the type checker. Tool + workflow hardened (c5beaec).
- [x] AA mutation-control rerun 50451762586 read 2026-12-19 Pacific: nanoda rejected the one-line mutation of
      `aaronson_ambainis_explicit`'s proof term in its type checker (src/tc.rs:1006 assert_def_eq), main passed, controls
      behave → audits/aaronson-ambainis.md upgraded to two kernels with shared inputs (mutation on `_explicit` only).
      Reviewer fixes applied; workflow now runs the mut check with 1 thread + RUST_BACKTRACE=1.
- [x] OSF nanoda coverage rerun DONE 2026-12-20 Pacific (run 50734639256): export byte-identical, RECORD coverage OK,
      mutation of `lower_bound` (last export line) rejected in check_declar (tc.rs:92 path) → audits/online-steiner-forest-greedy.md §4a.
      Tool extension DONE: mutate_export.py `auto` donor + workflow "muta" step on the first theorem (headline), reviewed.
- [x] ED nanoda coverage rerun DONE 2026-12-21 Pacific (run 50980391477, new audit-element-distinctness-nanoda-v2.yml):
      export byte-identical to Robin's, RECORD coverage OK (45,579 = nanoda count), `tagged_hard` (last line) mutant
      rejected cleanly; headline `circuit_lower` mutant rejected but attribution pending (reviewer High: later decls could
      unfold it). Workflow now adds `mutt` (muta truncated after the target line) + job gates.
- [x] ED `mutt` rerun DONE 2026-12-22 Pacific (run 51255474740): maint (truncated unmutated prefix) passed, 45,551 decls;
      mutt rejected at tc.rs:1006:71 def_eq → headline `circuit_lower` attribution shown, conditional on export order.
      mutt/maint/GATE ported to audit-generic.yml; after review: tools/prefix_check.py + tightened gates (not yet run).
- [x] ED prefix-check rerun DONE 2026-12-23 Pacific (run 51517009231): PREFIX refs to target 0 (83,730 const refs
      scanned), GATE diff only line 8739404, GATE maint 45,551 = 45,551, mut/muta/mutt rejected at tc.rs:1006 def_eq.
      "conditionally" dropped for (a)/(b) in audits/element-distinctness-superlinear.md; (c) source reading remains.
      Cosmetic gate-logging fix committed (brace group; not yet run).
- [x] UGC coverage run 51731802351 read 2026-12-25 Pacific: export byte-identical (324a6b4b…6e92), RECORD OK, 71,042 = nanoda,
      GATE all pass (theorem11 is the last export line), STMTCONST modules all Init/Mathlib/Model; the 4 Mathlib modules exist in
      mathlib4 d13f23b (Real moved to Mathlib.Basic.Real.Basic). audits/unique-games-theorem.md §2b result. Reviewer pass done.
- [ ] **Then (low priority, ~20–35 min runner time each, public repo so not billed; dispatch at most once per session):**
      rerun earlier audits through audit-generic.yml for record-level + mutation coverage of nanoda (now incl. mutt/maint +
      prefix_check + GATE, which fails the job on a missing headline control) — ED done (v2 workflow); UGC done 2026-12-25; Goel
      done 2026-12-27; TC0 done 2026-12-28; Cruz dispatched 2026-12-28; next Ni (inputs in each audit file / LOG). UGC is Lean 4.34.1; ED used its own v2 workflow, so check
      audit-generic.yml's inputs fit before dispatching. Read the new "HEADLINE MUTATION CONTROL" line: count it only if
      the backtrace shows check_declar without an infer frame and the target is late in the export (else a later
      declaration may have unfolded it). If it is ACCEPTED, the donor type may be defeq to the target's: retry with
      another donor, not a finding. Optionally rerun AA once so `aaronson_ambainis` itself gets the headline mutation.
- [x] Aaronson–Ambainis audit DONE 2026-12-17 UTC: confirmed as formally stated by `leanchecker --fresh` (run
      49983196645), statement check vs arXiv wording; nanoda coverage in doubt (audits/aaronson-ambainis.md §5a).
- [ ] Low priority Track B triage: Bhattacharjee, "Superlinear Wire Lower Bounds Toward P Versus NP" (preprints.org,
      5 Nov 2026, AI-assisted, not peer reviewed): E^NP > cN√log N wires for circuits with large/weighted
      symmetric/threshold gates; rests on OAI26 Thm D.1. Unweighted-SYM part follows from OAI26 Cor 1.4 by L1
      (ideas/08). Before resuming OP1: read Sakai–Seto–Tamaki–Teruyama JCSS 2019 and Tamaki TR16-100 in full.
- [ ] Next audit after that: pick from the kingy.ai tracker (2026-12-11: fetch of
      kingy.ai/mathematics-science-breakthrough-tracker/ needs a permission nobody answered in the run; ask
      Sebo to approve it or paste the list. Leads from search snippets only, unverified: OpenAI "ten
      advances" incl. permanent arithmetic-formula lower bound ~n^4/log n; Zhou; van Bremen–Pote.)
      Old text: pick from the kingy.ai tracker a new claim with a Lean artifact and no independent
      replay; reuse leanchecker-control.yml's pattern (fresh replay + planted-false-theorem control).

- [x] Tooling: SAT exact-circuit solver, Lean export, Lean checks via GitHub Actions (2026-12-06)
- [x] Survey: write `ideas/00-landscape.md` (2026-12-06) — the main known approaches to P vs NP
      (circuit lower bounds, proof complexity, GCT, Williams' algorithms-to-lower-bounds
      / ACC0, hardness magnification, meta-complexity / MCSP, Kolmogorov approaches),
      what each achieved, which barrier stops it. Cite only papers actually found.
- [x] Track B: verify the current best explicit general-circuit lower bound
      (Li–Yang 2022, ~3.1n?) from the paper; summarize their method and where
      computer search could help, in `ideas/01-linear-lower-bounds.md`.
- [x] Track A: pick the most promising approach from the survey (likely hardness
      magnification or Williams' paradigm); write `ideas/02-*.md` with full
      barrier check before any attempt.
- [x] (DONE 2026-12-07: confirmed by two kernels, see audit file) Audit the superlinear element-distinctness bound.
      Fetch OpenAI's "matrix multiplication exponent is nine-fourths" preprint (Thm 2.2;
      github.com/openai/math), Daniel Weis's Nov 25 note, and rille111/matmul-9-4-listdistinct.
      Goal: independently check the tensor-network → Boolean-circuit translation (2n + 4s
      vertex embedding) — on paper first, then in Lean (build locally only in interactive
      sessions; in scheduled runs push and use GitHub Actions). Record exactly which
      upstream lemmas are trusted vs. checked. Report to Sebo; do not post anywhere.
- [x] Audit 3-SAT (17/7)n bound — COMPLETE (2026-12-07): confirmed as formally stated, size caveat (audits/3sat-17-7-bound.md): statement check + reviewer DONE;
      rebuild/kernel replay running in Actions (audit-3sat-replay.yml). Record result.
- [x] Read ED replay run 47746781219 (2026-12-07): PARTIAL — silent exit 0, no negative
      control, logs lost, --help anomaly. Recorded in audit §3. Fixed workflow v2 pushed.
- [x] (DONE 2026-12-07, see LOG: ED confirmed, two kernels) Read ED replay v2 (`audit-element-distinctness-v2.yml`): console "Print all logs"
      step via `gh api repos/SeboALee/circuit-complexity-lab/actions/jobs/<id>/logs`. Check controls
      (NegControlImport: plain pass, --fresh FAIL; NegControl FAIL), fresh exit, time, AXIOMS lines,
      package state. If a control file failed to elaborate (Lean API names), fix and rerun.
      Then update audit §3 verdict + adversarial review of the new verdict.
- [x] (old, done for 3-SAT) When both replays finish: read logs (`gh run view <id> --log`), record axioms, leanchecker
      results, any failures in the audit files. A failure of `--fresh` because the flag is
      unsupported is a tooling issue, not a finding — then try lean4checker instead.
- [ ] Next audit candidates (from kingy.ai tracker, Dec 2026), pick by: has Lean artifact,
      no independent replay reported yet, statement checkable by reading:
      Tomar — triaged, skip (audits/tomar-kronecker-linear.md);
      Zhou Ω(N(log N)^η) SAT encoding (revision); van Bremen–Pote decomposable circuits.
- [x] Check whether anyone has already published an independent audit of that translation
      (tracker, Aaronson blog, GitHub issues) before investing heavily.
- [~] Track B: Mishra–Santhanam read (§1). Crowded: community Lean formalization already
      in progress (cslib-frontier #4322); authors think 4n is near gate elimination's limit.
      Deprioritized. Old item: map its case analysis; search whether anyone has machine-checked it. If not, plan a
      Lean/SAT check of its finite cases — a concrete, useful contribution. ECCC TR26-260 rev. 1 in full; map
      its case analysis; search whether anyone has machine-checked it. If not, plan a
      Lean/SAT check of its finite cases — a concrete, useful contribution.
- [ ] Track B: reproduce a known small gate-elimination case analysis with SAT to
      validate tooling for linear lower bound work.
- [x] (DONE 2026-12-11: 4-input table matches Soeken et al. 2017 Table I / Knuth 7.1.2 exactly, results/b2_size_4input_validation.md) Tooling validation (2026-12-08): exact B2 sizes of all 3-input functions — SAT and independent
      BFS agree on all 256 (results/b2_size_3input.json). 4-input (222 NPN classes) too slow on the
      sandbox; Actions `sat-sizes-4input.yml` run 47995642595 FINISHED (success, 2026-12-08). Next: read its log, compare with Knuth TAOCP 4A
      §7.1.2 table (look the table up in the book/a citable source — do not use remembered numbers),
      stating the convention (negated literals = size 0 here). Lower bounds rest on uncertified UNSAT.
- [x] Track A: Tell OP2 (E^NP vs THR∘THR) barrier + literature check DONE 2026-12-11 (ideas/06): route already
      executed by Chen–Tal–Wang 2026 (n^{2.5−ε} gates); deprioritized. Next Track A pick: re-read ideas/05
      (OP1 SYM circuits, OP3 Karp–Lipton) and choose; unread lead arXiv:2612.00720 (fetch permission needed).
- [~] MOD3 exact sizes (ideas/04): n=3,4 certified; n=5 r=1 needs the g=8 refutation (>2 h solve, proof >3.5 GB; use --stream; only in a long interactive session);
      n=5 r=0,2 need g=9 (probably beyond 8 GB with pysat). Local compute only.
- [x] First adversarial review pass on whatever is in `ideas/` so far.

## Parked (old circuit-table plan; tooling for Track B if needed)
- [x] Independent RUP/DRUP proof checkers (`proof_check.py`, `drup_check.c`) — done 2026-12-11.
- [ ] Second, independently written SAT encoding; cross-check results.
- [ ] Exact sizes of all 3- and 4-input functions vs Knuth TAOCP 4A §7.1.2.
