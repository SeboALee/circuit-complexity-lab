# Project brief — read this first, every session

## What this is
A small, honest computational side project connected to P vs NP.
We compute the **exact minimum circuit size** of small Boolean functions over
the full binary basis B2 (every gate = any 2-input Boolean function, fan-out
unlimited, size = number of gates) using a SAT solver. "Exact" means: we find
a circuit with g gates AND the solver proves that g-1 gates is impossible.

## What this is NOT
- It is NOT a proof or a disproof of P vs NP, and nothing here will be one.
  Exact small-circuit results do not, by themselves, give super-polynomial
  lower bounds.
- Never write "solved", "breakthrough" or similar in any file, commit or message.
- Any result that disagrees with a published value, or looks new, is a
  **flag for human expert review**, not a claim.

## Owner
Sebo Lee (GitHub: SeboALee). He is not a complexity theorist; explain results
plainly in the summary, one or two sentences.

## Files
- `circuit_sat.py` — SAT encoder + exact minimizer + circuit simulator.
  `min_size(n, truth_table)` returns `(size, circuit)`.
- `test1.py` — sanity tests against known small values.
- `NEXT.md` — ordered task queue. Do the top unchecked item.
- `LOG.md` — append-only research log. One dated entry per session.
- `results/` — machine-readable outputs (CSV/JSON), one file per experiment.

## Standing rules for every session
1. Read this file, then `NEXT.md`, then the last 3 entries of `LOG.md`.
2. `pip install --break-system-packages python-sat` if `pysat` is missing.
3. Run `python3 -u test1.py` first. If any value differs from "expected",
   STOP, log it, and do not do further work that session.
4. Work on the top unchecked item in `NEXT.md` only. Budget: stop starting new
   computations after ~40 minutes of wall time. Use `timeout` on every long
   command and `python3 -u` so output isn't lost.
5. Every circuit reported must be re-simulated against the target truth table
   (`evaluate`). Every lower bound must come from an UNSAT result, and the log
   must say which.
6. Compare results with published values when they exist. If you cite one,
   cite where it comes from (paper/book + section) and mark it "unverified" if
   you could not check the source in that session. Never invent a reference.
7. Save results to `results/`, append a `LOG.md` entry (date, what ran, result,
   time taken, anything surprising, dead ends), tick or update `NEXT.md`, and
   add new follow-up items if useful.
8. Commit with a clear message and push to `main`.
9. End with a 1–2 sentence plain-English summary for Sebo.

## Known reference points (check, don't trust blindly)
- Knuth, TAOCP Vol. 4A, §7.1.2: exact B2 costs of all 4-variable functions;
  reported maximum is 7 gates. (verify the exact statement before relying on it)
- Kojevnikov, Kulikov, Yaroslavtsev, "Finding efficient circuits using
  SAT-solvers" (SAT 2009): the SAT encoding approach used here.
