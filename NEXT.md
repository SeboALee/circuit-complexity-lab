# Task queue (do the top unchecked item)

- [x] Build SAT encoder and verify on XOR2, AND3, PAR3, MAJ3, PAR4 (2026-12-06)
- [ ] Certified lower bounds: write `proof_check.py`, a small independent RUP/DRUP
      checker (forward unit-propagation check of each proof clause, ends in the
      empty clause). Make `min_size` optionally use Glucose4 with `with_proof=True`
      and check every UNSAT step. Test on the five known functions. Log timings.
- [ ] Exact B2 size of all 256 three-input functions (with proof checking);
      record the size distribution in `results/n3_sizes.csv`. Use multiprocessing.
- [ ] Group 4-input functions into NPN classes (expect 222 classes), compute exact
      size for one representative per class, save `results/n4_npn_sizes.csv`.
      Compare the maximum and the distribution with Knuth TAOCP 4A §7.1.2.
      Split across sessions if needed; save partial progress.
- [ ] Second, independently written encoding (different variable scheme); confirm it agrees with circuit_sat.py on all 3- and 4-input results.
- [ ] Speed up the verifier: symmetry breaking (ordered gate inputs, topological
      ordering), compare CaDiCaL / Glucose / other pysat solvers. Log before/after.
- [ ] Exact sizes of named 5-input functions: MAJ5, PAR5, threshold-2-of-5,
      MOD3 of 5 bits. Literature check for published values first.
- [ ] Generate–verify search (FunSearch-style) for upper bounds on 6–8 input
      functions (e.g. MAJ, MOD3): pool of circuit-building programs in
      `results/pool/`, scored by simulation; keep best; log each generation.
- [ ] Write `results/SUMMARY.md`: what was computed, what matches literature,
      what is unverified, open questions for an expert.
