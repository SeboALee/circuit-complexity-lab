# Task queue (do the top unchecked item)

- [x] Build SAT encoder and verify on XOR2, AND3, PAR3, MAJ3, PAR4 (2026-12-06)
- [ ] Exact B2 size of all 256 three-input functions; record distribution of sizes
      in `results/n3_sizes.csv`. Cross-check: every value must be ≤ the 4-input max.
- [ ] Group 4-input functions into NPN classes (expect 222 classes), compute exact
      size for one representative per class, save `results/n4_npn_sizes.csv`.
      Compare the maximum and the distribution with Knuth TAOCP 4A §7.1.2.
      Split across sessions if needed; save partial progress.
- [ ] Speed up the encoder if n=4 is slow: add symmetry breaking (gate inputs
      ordered, gates topologically sorted by first input), try other solvers
      (Glucose, Kissat via pysat). Log before/after timings.
- [ ] Exact sizes of named 5-input functions: MAJ5, PAR5, threshold-2-of-5,
      MOD3 of 5 bits. Compare with any published values found.
- [ ] Write `results/SUMMARY.md`: what was computed, what matches literature,
      what is unverified, open questions for an expert.
