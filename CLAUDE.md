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

## Method — borrowed from the big AI-assisted math results (2023–2026)
Every one of them pairs a creative generator with a strict automatic checker,
and only trusts what the checker accepts:
- FunSearch (DeepMind, Nature 2023, cap sets) and AlphaEvolve (DeepMind 2025;
  complexity-theory gadgets, arXiv:2509.18057): evolve *programs* that build
  objects; a deterministic evaluator scores them; keep a diverse pool.
  AlphaEvolve also evolved its *verifier* to run up to 10,000x faster.
- AlphaProof-style formal search (DeepMind, arXiv:2605.22763, Erdős problems)
  and OpenAI's Navier–Stokes claim (Sept 2026): generate, then machine-check in
  Lean; split the problem into variants (prove vs disprove) and attack in parallel.
- Erdős-problem work (arXiv:2601.22401): biggest failure mode was results that
  were already known ("rediscovery"). Literature check before any novelty claim.

How this project applies it:
1. **Certified lower bounds.** A size-g lower bound is an UNSAT result. Generate
   the solver's DRUP/DRAT proof (pysat Glucose4 `with_proof=True` works) and check
   it with an independent checker before calling a bound verified. Our SAT
   analogue of "checked in Lean".
2. **Certified upper bounds.** Every circuit is re-simulated on all inputs.
3. **Generate–verify search for bigger n.** Where exact SAT is too slow, the
   session itself proposes circuit-building programs/heuristics (the "LLM" step),
   scores them with the simulator, keeps the best in `results/pool/`, and
   iterates. Upper bounds only; never call them optimal without UNSAT proof.
4. **Speed up the verifier** (symmetry breaking, better encodings, solver choice)
   and log before/after timings, as AlphaEvolve did.
5. **Parallel variants.** Use all CPU cores (`multiprocessing`) on independent
   functions/sizes.
6. **Literature check** before writing that anything is new.
7. **Human review** of anything surprising. For every newly reported circuit, run
   `lean_export.py`-style export into `lean/` so Lean can check it. Do NOT
   download Lean in scheduled runs. GitHub Actions (`.github/workflows/
   lean-check.yml`) checks every file in `lean/` on each push. After pushing,
   wait ~1 minute and run `gh run list -R SeboALee/circuit-complexity-lab
   --limit 3`; record pass/fail in LOG.md. A failed Lean check is a STOP-and-flag.

## Trust gap — label results accurately
A checked UNSAT certificate proves only that the *formula* has no solution. It
does not prove the formula correctly encodes "a g-gate circuit computes f".
An encoding bug would make a valid certificate support a false claim.
- Label lower bounds "certified relative to the encoding", not "proved".
- Reduce the gap with cross-checks: published tables (Knuth 4A §7.1.2) and a
  second, independently written encoding; record agreement counts in LOG.md.
- Fully closing it needs a formal (e.g. Lean) proof of encoding correctness.
  Only consider that if a result looks new; ask the owner first.

## Known reference points (check, don't trust blindly)
- Knuth, TAOCP Vol. 4A, §7.1.2: exact B2 costs of all 4-variable functions;
  reported maximum is 7 gates. (verify the exact statement before relying on it)
- Kojevnikov, Kulikov, Yaroslavtsev, "Finding efficient circuits using
  SAT-solvers" (SAT 2009): the SAT encoding approach used here.
