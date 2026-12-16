# Project brief — read this first, every session

## Goal
Attempt to resolve **P vs NP** (Clay Millennium Prize Problem), chosen by the
owner, Sebo Lee (GitHub: SeboALee). He wants a real attempt, run honestly.

Clay's bar (claymath.org/millennium-problems/rules): publication in a qualifying
outlet, at least two years after publication, and general acceptance by the
mathematics community. Clay accepts no direct submissions. So the only output
that matters is an argument that survives expert scrutiny. Plausible-looking
proofs with gaps are worth nothing and are the main failure mode to guard against.

## Ground rules (non-negotiable)
1. **Never claim a proof.** No "solved", "proved P≠NP", "breakthrough" in any
   file, commit or message. Anything that survives our checks is a
   "candidate for expert review", nothing more.
2. **Never publish or contact anyone.** No posting, emailing, arXiv, social media.
   Anything promising goes to Sebo in the summary; he decides next steps
   (an expert reviews before anything leaves the repo).
3. **Barrier check first.** Every approach must explain, in writing, how it avoids
   all three known barriers, or it is rejected before work starts:
   - Relativization (Baker–Gill–Solovay 1975)
   - Natural proofs (Razborov–Rudich 1997)
   - Algebrization (Aaronson–Wigderson 2008)
   Also check against known no-go results specific to the method (e.g. limits of
   gate elimination, monotone vs general circuits, GCT occurrence obstructions).
4. **Literature check.** Before working an idea, search for it (arXiv, ECCC, Google
   Scholar). Most "new" ideas are known and known to fail. Record what was found.
5. **Adversarial review.** Every claimed lemma gets a separate reviewer pass
   (a subagent that did not write it) whose only job is to find the flaw.
   Log what it found.
6. **Machine-check what can be checked.** Finite/combinatorial lemmas go into Lean
   (`lean/`, checked by GitHub Actions on push; read the result with
   `gh run list -R SeboALee/circuit-complexity-lab --limit 3`). Finite facts can
   also be checked by SAT with proof certificates (`circuit_sat.py`).
   Never download Lean in scheduled runs.
7. **Dead ends are results.** Log every rejected approach and why in `DEAD_ENDS.md`
   so no future session repeats it.

## Money rule (owner's instruction, 2026-12-11)
Sebo does not want to be charged anything. The GitHub Actions spending limit stays at $0: only the free
monthly minutes (2,000 Linux minutes on the free plan, reset each billing cycle) may be used.
- Before dispatching any workflow, estimate its minutes (jobs x expected duration). No matrix of many
  long jobs. Prefer doing work in the session workspace when it fits.
- If GitHub refuses to start jobs ("spending limit"), the free minutes are used up: do not retry, do not
  suggest raising the limit; queue the run in NEXT.md for after the monthly reset and do local work.
- Never sign up for, enable or suggest any paid service.

## Research program (two tracks)
**Track A — the main problem.** Pick one approach at a time from `NEXT.md`,
barrier-check it, literature-check it, then push it as far as it honestly goes.
Expected outcome of almost every attempt: a documented dead end.

**Track B — independent auditing (current top priority, see ideas/03).**
Oct–Dec 2026 brought a wave of AI-lab circuit lower bound claims (most with partial
Lean artifacts). The best explicit B2 bound is now Mishra–Santhanam 4n − O(log n)
(ECCC TR26-260, preprint, AI-elicited); a superlinear bound for element distinctness is
claimed from OpenAI's 9/4 matmul preprint. Audit procedure for any claim (including
links Sebo sends): (1) write the exact statement; (2) list what is Lean-checked vs
trusted; (3) replay the Lean independently, check axioms and no `sorry`;
(4) check that formal definitions match the informal claim; (5) attack unchecked steps
(paper, small counterexamples, Lean); (6) adversarial subagent review; (7) verdict file
`audits/<name>.md`: confirmed / gap / error, with scope. Never post or contact authors;
Sebo decides.

## Files
- `NEXT.md` — task queue; do the top unchecked item.
- `LOG.md` — dated log, one entry per session.
- `DEAD_ENDS.md` — rejected approaches and the reason.
- `ideas/` — one markdown file per approach: statement, barrier analysis,
  literature found, status.
- `circuit_sat.py`, `lean_export.py`, `lean/` — exact-computation and Lean tools.
- `results/` — data from computations.

## Every session
1. Read this file, `NEXT.md`, the last 3 entries of `LOG.md`, and `DEAD_ENDS.md`.
2. Do the top unchecked item in `NEXT.md` (about 40 minutes of work).
3. Apply the ground rules above.
4. Update `LOG.md`, `NEXT.md`, `DEAD_ENDS.md`/`ideas/` as needed; commit with a
   clear message ending in the session's attribution lines; push to `main`.
   Commit under Sebo's account (owner's instruction, 2026-12-09): before committing run
   `git config user.name "Sebo Lee"` and
   `git config user.email "226401814+SeboALee@users.noreply.github.com"`,
   and keep the Co-Authored-By: Claude trailer so AI authorship stays visible.
   Commit with Sebo's local time zone so commits land on the right day of his GitHub contribution graph
   (owner's request, 2026-12-15): `TZ=America/Los_Angeles git commit ...`. Use the real current time; never
   backdate or fake commit dates.
5. End with a 2–3 sentence plain-English summary for Sebo, including an honest
   status (e.g. "dead end, here's why" or "candidate needs expert review").
