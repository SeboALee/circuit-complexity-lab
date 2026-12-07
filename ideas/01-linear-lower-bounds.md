# Track B: explicit linear lower bounds for B2 circuits

## Status of the frontier (checked 2026-12-06)
| Result | Bound | Function | Status |
|---|---|---|---|
| Blum 1984 | 3n − o(n) | explicit | published |
| Find–Golovnev–Hirsch–Kulikov, FOCS 2016 (journal 2023) | (3 + 1/86)n − o(n) | affine dispersers (sublinear dim.) | published |
| Li–Yang, STOC 2022 (ECCC TR21-023) | 3.1n − o(n) | affine dispersers | published |
| Mishra–Santhanam, ECCC TR26-260 rev. 1 (3 Nov 2026) | 4n − O(log n) | affine disperser for dim. O(log n) (Xin Li's construction); 4n − O(d) for any dim-d disperser | **preprint, not peer reviewed** |
| Yianni–Allahyar, arXiv:2611.30887 | (17/7 − o(1))n ≈ 2.43n | binary-encoded 3-SAT | preprint; below 3n, notable only since the function is in NP |

## Hard ceiling
Golovnev–Hirsch–Knop–Kulikov, "On the Limits of Gate Elimination" (MFCS 2016; JCSS 2018):
gate elimination cannot exceed cn for a constant c. So Track B can at best push the
constant; it cannot lead to super-linear, let alone super-polynomial, bounds.

## Method (gate elimination)
Repeatedly fix (substitute) an input or an affine/parameter restriction, show the
function stays hard on the restricted domain, and that each step removes ≥ c gates.
Improvements come from handling "bottleneck" local configurations where only fewer
gates can be removed. Li–Yang: sharper case analysis cuts bottlenecks.
Mishra–Santhanam: substitute on independent parameters instead of raw inputs.

## Where our tools could genuinely help
1. **Checking case analyses.** These proofs are large finite case analyses of local
   circuit configurations. A SAT/Lean check of every case is exactly what formal
   tools are good at, and a check of Mishra–Santhanam would itself be useful to
   the community (if not already done — search first).
2. **Searching for improved local cases.** Enumerate small circuit neighbourhoods with
   SAT to find which configurations allow eliminating more gates (computer-aided
   case analysis; FGHK used ideas in this spirit — verify).

## Next steps
- Get the Mishra–Santhanam PDF (revision 1) and map its case structure.
- Search whether anyone has formalized it (Lean/Coq/SAT) yet.
- Decide: formal check of their cases (useful, achievable) vs. trying to push past 4n.
