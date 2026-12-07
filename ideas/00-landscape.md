# Landscape of approaches to P vs NP (as of 2026-12-06)

Sources listed were actually found and opened/seen in search results this session.
"Unverified" = seen only in an abstract or secondary source.

## The three barriers (any approach must get around all of them)
| Barrier | What it rules out |
|---|---|
| Relativization (Baker–Gill–Solovay 1975) | Proofs that work unchanged relative to every oracle (pure diagonalization/simulation). |
| Natural proofs (Razborov–Rudich 1997) | Lower-bound proofs based on an efficiently checkable property true of most functions — assuming strong pseudorandom functions exist. Covers most classical circuit lower-bound techniques. |
| Algebrization (Aaronson–Wigderson 2008) | Proofs that survive algebraic extensions of oracles (covers arithmetization-based results like IP=PSPACE). |

## Approaches
### 1. Explicit lower bounds for general (B2) circuits — gate elimination
- Frontier (peer reviewed): 3.1n − o(n) for affine dispersers, Li & Yang, STOC 2022
  (ECCC TR21-023). Before that (3 + 1/86)n by Find–Golovnev–Hirsch–Kulikov (FOCS 2016),
  and 3n by Blum (1984).
- **New preprint (not yet peer reviewed):** Mishra & Santhanam, ECCC TR26-260
  (v1 19 Oct 2026 claimed 3.5n − o(n); revision 1, 3 Nov 2026, claims 4n − O(log n)).
  Proves 4n − O(d) for any affine disperser for dimension d, then uses Xin Li's
  explicit disperser for dimension O(log n). Gate elimination with substitutions on
  "independent parameters". Builds on FGHK and Li–Yang.
- Also a preprint: Yianni & Allahyar, arXiv:2611.30887, (17/7 − o(1))n ≈ 2.43n for
  binary-encoded 3-SAT (Lean proofs, AI-assistance disclosure; unverified). Weaker than
  Blum's 3n; notable only because the function is 3-SAT itself (in NP).
- Barrier status: linear bounds are far from super-polynomial. **Proven limit:**
  Golovnev–Hirsch–Knop–Kulikov, "On the Limits of Gate Elimination" (MFCS 2016; JCSS
  2018): gate elimination cannot beat cn for a constant c depending on substitutions
  per step. Gate elimination can never give P ≠ NP.
- Note: in the De Morgan basis U2 (not B2): Lachish–Raz 4.5n − o(n) (STOC 2001);
  Iwama–Morizumi 5n − o(n) (2002; journal version Iwama–Lachish–Morizumi–Raz).
  Amano–Tarui: such arguments cannot pass 5n.

### 2. Williams' algorithmic method (algorithms ⇒ lower bounds)
- Faster-than-brute-force SAT / derandomization algorithms for a circuit class C imply
  lower bounds against C. Gave NEXP ⊄ ACC0 (Williams 2011), later NQP ⊄ ACC0
  (Murray–Williams, STOC 2018).
- Barrier status (Williams, "Non-uniform ACC circuit lower bounds", §1): avoids
  relativization and algebrization only informally (the SAT algorithms break with
  oracles/algebraic extensions); not natural because it violates *constructivity*
  (proof by contradiction via a time hierarchy). Caveat (Williams, "Natural Proofs
  Versus Derandomization", STOC 2013): NEXP ⊄ C is equivalent to a constructive property
  useful against C, so these bounds are natural-like except for largeness.
  Each step only reaches slightly stronger classes.
- Open frontier: lower bounds against ACC0∘THR, depth-2 threshold circuits, and
  improving general-circuit bounds via algorithms (Tell, Toronto lecture notes 2025).

### 3. Hardness magnification / meta-complexity (MCSP)
- Slightly superlinear lower bounds for certain problems (e.g. MCSP variants) would
  imply major separations. Chen–Hirahara–Oliveira–Pich–Rajgopal–Santhanam
  (ITCS 2020; JACM 2022): some instances avoid natural proofs, BUT a **locality barrier**:
  known magnification theorems extend to circuits with local oracles, so known
  lower-bound techniques (which also work with such oracles) cannot be plugged in.

### 4. Geometric complexity theory (GCT)
- Algebraic route (permanent vs determinant, VP vs VNP). Bürgisser–Ikenmeyer–Panova
  (JAMS 2019): **occurrence obstructions cannot work**; multiplicity obstructions
  remain open. Very long-range program; far from Boolean P vs NP.

### 5. Proof complexity
- Super-polynomial lower bounds for all propositional proof systems ⇔ NP ≠ coNP
  (which implies P ≠ NP). Known bounds only for specific systems. (Not yet looked up
  in detail this session.)

### 6. Unprovability / bounded arithmetic
- Results that strong lower bounds are unprovable in weak theories (e.g. Li–Oliveira,
  "Unprovability of Strong Complexity Lower Bounds in Bounded Arithmetic", STOC 2023). Explains difficulty; not a route.

## Takeaways
- No known approach has a credible path to P ≠ NP. Every active program is stuck on
  a barrier or advances only within restricted circuit classes.
- Realistic, recognized progress happens at frontiers: linear B2 bounds (Track B),
  and algorithmic-method lower bounds for slightly stronger classes (Track A).
- The B2 frontier moved in Oct–Nov 2026 (Mishra–Santhanam preprint). Anything we do
  in Track B must start from that paper, not from Li–Yang.
