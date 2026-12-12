# 05 — Track A survey: open problems from Tell's "Algorithmic Approaches to Lower Bounds" (Fall 2025)

Source: Roei Tell, lecture notes, lecture 11 (cs.toronto.edu/~roei/2025 alg lbs/lecture 11.pdf), read
2026-12-11 (via a summarising fetch; re-read the PDF before relying on exact wording).

Open problems stated there:
1. An NP problem hard for constant-depth, linear-size SYM circuits (no lower bounds for SYM circuits known).
2. A problem in E^NP hard for polynomial-size LTF∘LTF circuits. Known: Kane–Williams (STOC 2016), a problem
   in P needs Ω̃(n^2.5) wires for LTF∘LTF; Chen–Williams (CCC 2019): a CAPP algorithm for poly-size MAJ∘MAJ in
   time 2^{n/n^{ω(1)}} would give NEXP ⊄ P/poly.
3. Karp–Lipton improvement: NP ⊂ P/poly ⇒ PH ⊂ i.o.P^NP/n (Chen–McKay–Murray–Williams CCC 2019: equivalent
   to P^NP not having size-n^k circuits for every k).
4. Assuming prBPP ⊆ prNP, prove NE needs circuits of size 2^{εn}.
5. From prBPP = prP, derive stronger lower bounds than from nondeterministic CAPP algorithms.
6. (Remark 7) PRGs for AC0[⊕] matching its known lower bound (long-standing).

## Pick for Track A (tentative): Open Problem 2 via the algorithmic route
Why: it has a concrete algorithmic target (a nontrivial CAPP/#SAT algorithm for MAJ∘MAJ), and the Oct–Nov 2026
wave of subexponential counting algorithms (tensor-network #SAT; Strassle–Subercaseaux NTIME[t] ⊆
DTIME[2^{O(t/√log t)}]) is exactly the kind of tool the algorithmic method feeds on.
Barrier check (to be written in full before any work, per CLAUDE.md rule 3): the algorithmic method is known to
avoid relativization and natural proofs in its known instances (Williams ACC lower bounds), and algebrization is
not known to block it; but each new instance must be argued, not assumed.
Next step: literature check whether the 2026 counting algorithms already give MAJ∘MAJ CAPP speedups (likely
already explored by the authors of those preprints). Expected outcome: known or blocked; record either way.

**Update 2026-12-11:** done in ideas/06. The Chen–Williams sentence above is misquoted (their CCC 2019 abstract
says a *non-trivial* 1/poly-error CAPP for MAJ∘MAJ gives NEXP ⊄ THR∘THR). The route was executed by
Chen–Tal–Wang 2026 (E^NP needs n^{2.5−ε} THR∘THR gates). OP2 deprioritized for Track A.
