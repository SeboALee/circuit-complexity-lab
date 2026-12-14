# Audit (triage + partial): rank of 3×3 matrix multiplication over F2
## Rudich–Rousseau "≥ 22" (arXiv:2610.01639) and Tomar "= 23" (arXiv:2610.11823)

**Date:** 2026-12-13 (scheduled run). **Status:** partial audit, no verdict on the proofs.
**Bearing on P vs NP:** none (restricted algebraic model, fixed 3×3 format). Recorded as Track B practice.

## 0. Why this target
Picked from the kingy.ai tracker (page read 2026-12-13, last modified 2026-12-11): record
`cs-matrix-multiplication-recursive-3x3-lower-bound-2026` says the author-supplied formalization of
Rudich–Rousseau (RR) "has no independent semantic audit". Literature search the same day found a newer claim
that supersedes RR's bound: Tomar, "The rank of 3x3 matrix multiplication over F2 is 23", arXiv:2610.11823
(v1 8 Oct 2026, v3 19 Oct 2026). Its Lean proofs import a "frozen port" that names RR's definitions
(`FullTable.*`); we have not verified that this port is byte-identical to RR's Zenodo deposit. Both are covered here.

## 1. Exact statements
**RR (from the paper, §3–§5; the Lean files were NOT read, see §3):**
`theorem recursive_algorithm_multiplications_at_least_22 : RecursiveAlgorithmMultiplicationsAtLeast 22`, where
`RecursiveAlgorithmMultiplicationsAtLeast n := ∀ steps : List Step, DoesMatrixMultiplicationOnBlocks steps → n ≤ multiplication_count steps`,
`DoesMatrixMultiplicationOnBlocks steps := ∀ m, ∀ A B : BlockGrid m, program_output steps A B = A * B`
(BlockGrid m = 3×3 matrix of m×m real matrices). A `Step` is fromA/fromB/add/sub/scale (w : ℤ)/mul/toC.
In words: every straight-line program with integer scalars, no added constants, that multiplies 3×3 block
matrices correctly for every block size uses ≥ 22 `mul` steps. Equivalent (via their layer 01/02 facts) to
**Implied by** (not equivalent to) rank of ⟨3,3,3⟩ over F2 ≥ 22: RR fact (7), via a formalized Hopcroft–Kerr
reduction (general straight-line programs on blocks → integer decomposition → mod 2), per the paper. The converse
fails: F2 algorithms do not lift to the integers (RR §5.3).

**Tomar.** `lean/final/src/R22K/Final.lean` (sha256 330f8a7b… matches THEOREM.md) states only
`private theorem main : Top.RankGe23`; the public constant is produced by the custom `#k1top` command, and its
type and the definitions below are visible only in the authors' `lean/final/check/Check.out`, which we did not
reproduce:
```
R22K.Final.rank_ge_23 : Top.RankGe23
Top.RankGe23 := ∀ (n : ℕ) (a b c : Fin n → RootSound.M3), RootSound.IsDecomp a b c → 23 ≤ n
RootSound.IsDecomp a b c := ∀ (i j j' k k' i' : Fin 3),
    ∑ s, a s i j * b s j' k * c s k' i' = if j = j' ∧ k = k' ∧ i = i' then 1 else 0
RootSound.M3 := Matrix (Fin 3) (Fin 3) RootSound.F2      RootSound.F2 := ZMod 2   (a plain def)
```
Corollaries in the same module: `rank_eq_23` (adds existence of a decomposition, i.e. Laderman), `mm_equiv`
(C = AB convention), `table_23` and `recursive_23` (RR's table and recursive-algorithm statements at 23).

## 2. Do the formal definitions match the informal claims? (by hand)
- **Tomar `IsDecomp`:** the right side is the structure tensor of tr(ABC) = Σ A_ij B_jk C_ki, i.e. ⟨3,3,3⟩ in
  cyclic form. Check: the 27 naive terms a = e_ij, b = e_jk, c = e_ki satisfy it (the sum counts triples with
  i=i0=i0', j=j0=j0', k=k0=k0'). Rank is invariant under this relabeling, so `RankGe23` says exactly
  "rank of ⟨3,3,3⟩ over F2 ≥ 23". Not vacuous: `rank_eq_23` also proves a 23-term decomposition exists.
  **Matches as printed in Check.out.** Not inspected: the ring/sum instances on `RootSound.F2` (separate
  declarations, not printed) and the port source (not in the repo).
- **RR model (paper text only):** `value_at[x]?.getD 0` makes forward/out-of-range references 0 — harmless.
  Dead `mul` steps are counted — harmless for a lower bound. No constant-adding step (authors say so; Hopcroft–Kerr
  remove such constants, not formalized) — a stated, minor scope restriction. Correctness quantified over all
  block sizes m of real matrices, including m = 0 (trivially true there, harmless). Non-vacuity rests on RR
  fact (8) / Tomar's `recursive_23` + existence, as stated, not checked by us. **Matches as described, but
  unverified against the actual Lean source.**
- **Wang's table (used by both):** RR claim (§5.2 fact 1) that subspaces of M_3(F2) up to X ↦ PXQ and transpose
  form 496 classes, rows 9..0 = 1, 3, 14, 68, 162, 162, 68, 14, 3, 1. **Class counts independently recomputed (§4): match.**

## 3. What is checked vs trusted; replay feasibility
| item | status |
|---|---|
| RR Lean deposit (Zenodo 23047901, `lb22_zenodo.zip`, 82 MB) | **not obtained**: shell network blocks zenodo.org; Firecrawl refuses files > 50 MiB; Actions minutes used up (money rule). Not worked around. |
| RR build | authors: 3,521 modules, 11.1 h on one core (3.7 h with 3 parallel) on an M2 Pro. Fits one free runner (6 h limit) only if parallel; ≈ 230–400 of the 2,000 free minutes. |
| Tomar repo `github.com/tejasvi/rank333-f2-kernel` @ 0c7c617 (2026-10-11) | cloned (393 MB); read THEOREM.md, VERIFICATION.md, Final.lean, Check.out, KMod library |
| Tomar full replay | **not possible from the released files alone; needs full regeneration (REGENERATE.md) at the authors' scale**: 150,678 packages, 14,185,917 modules, ≈ 530,000 vCPU-hours (authors' figure). Private proof bodies are deleted after build, so the release cannot be re-checked by a kernel without regenerating them. |
| Tomar independent kernels | authors state lean4checker, nanoda, lean4lean were **not** run on the final closure. Their independent evidence: `leanchecker` on a seeded 0.1% sample (5,912 pass / 0 fail / 3,253 not checkable in the final set, i.e. 35% of the sample not checkable; the sample contains **no** modules of cases II, I, I13 = 5,049,085 of 14,185,917 modules), and a pre-registered regeneration of 24 case-II/I/I13 packages (6,390 pass / 0 fail / 43 not checkable by leanchecker; the 43 replayed only "at the exported level"). |
| Tomar axioms | authors' C3/C4: `#print axioms` = [propext, Classical.choice, Quot.sound] on all five theorems; name scan finds no sorryAx / ofReduceBool / trustCompiler / native_decide. We did not run Lean (CLAUDE.md: no Lean download in scheduled runs). |
| KMod meta library (custom `#kpub`, `#k1top` commands) | read by us: every declaration goes through `addDecl` (kernel-checked); `unsafe evalConstCheck` only evaluates a proof-producing combinator whose output is then kernel-checked. grep of all 725 shipped `.lean` files and generators: no `addDeclWithoutChecking`, `implemented_by`, `extern`, `ofReduceBool`, `trustCompiler` outside the authors' checkers and the planted negative-control tests. The 14 M generated modules are not shipped as source and were not inspected. |
| Tomar C1 | "5,008,518 of 5,010,509 obligation entries walked"; 1,991 not walked. docs/pipeline.md l.33 and manifests/V5_CHECKLIST.md l.48 say they come from retired packages' audits (modules with no current producer, not on the final LEAN_PATH), which would make them irrelevant to the final closure. **Not verified by us** (the list `audit/C1_excluded_retired.tsv` is not in the repo). Low-priority expert question. |

## 4. Our independent finite check: Wang's 496 classes
`audits/rr-tomar-scripts/wang_orbits.c` (written from the definition; shares no code with RR/Tomar/Wang).
Enumerates every subspace of F2^9 once by reduced echelon basis (counts 1, 511, 43435, 788035, 3309747,
3309747, 788035, 43435, 511, 1 = Gaussian binomials, as computed by hand for d = 1..4), then union-find
over images under 6 left + 6 right transvections (generate GL_3(F2)) and transpose.
- Result: orbits by dimension 9..0 = **1 3 14 68 162 162 68 14 3 1, total 496** — matches RR's paper-stated counts (§5.2 fact 1).
- Control (no transpose): 1 3 17 95 239 239 95 17 3 1, total 710 — the count is sensitive to the group.
- Sanity: dimension 1 has 3 orbits (nonzero matrices by rank 1/2/3), as rank theory requires.
- Output: `results/wang_table_orbits.txt`. Runtime 44 s. This is an exact computation, not a certificate; it
  confirms the class counts only — not that RR's specific 496 representatives are pairwise inequivalent and
  cover every class (we never saw RR's list), and not any bound in the table.

## 5. Literature / independence found (2026-12-13)
- Tracker: no independent semantic audit of RR located (as of 2026-12-11).
- Tomar cites RR and supersedes it; Tomar's work is a second party's extension, not an audit of RR's
  definitions (it imports them).
- Not found: any independent replay of Tomar's proof, or any expert comment. Search was two web queries plus
  arXiv/Zenodo pages; not exhaustive.
- Context (from RR's intro, not checked): Bläser 2003 rank ≥ 19 (any field); Wang Mar 2026 ≥ 20 over F2;
  Wang and Yang et al. Sep 2026 ≥ 21 over F2.

## 6. Verdict (scope-limited)
- **RR ≥ 22:** no verdict. Statement as described in the paper reads as faithful; Lean not read or replayed.
  Superseded in strength by Tomar if Tomar is right.
- **Tomar = 23:** final statement **reads as faithful** (by-hand check, §2). Proof correctness rests on the
  authors' own Lean kernel runs over 14 M modules, a 0.1% sampled leanchecker replay (35% of the sample not
  checkable; cases II/I/I13, 5.0 M modules, not sampled at all) and a regeneration of 24 of those case packages;
  **no independent full replay is possible from the released files alone** (needs full regeneration). Our check of the shared table (§4) found no problem.
- Neither result says anything about non-integer (e.g. rational) bilinear algorithms or the general exponent ω.

## 7. What would move this forward
1. After the Actions reset, and only if Sebo wants it: one job to rebuild RR (≈ 4 h with 3 parallel modules,
   ≈ 240+ minutes; must download the 82 MB zip from Zenodo inside the runner) + `#print axioms` + read the
   Defs/Theorems files of layers 01, 02, 04 (≈ 1,000 lines). This gives a real independent check of RR's
   definitions (Tomar's `recursive_23` and `table_23` use a port of them; identity not verified).
2. Tomar's `check_closure.sh` (load public .oleans, print statement + axioms; "a few seconds, about 7 GB")
   would independently reproduce C3 (statement + axioms only: it "re-checks no proof", THEOREM.md), but needs the Lean toolchain + 8.6 GB Zenodo archives: not in a scheduled run.
3. Expert question: the 1,991 un-walked C1 obligation entries (§3).

## 8. Adversarial review (separate subagent, 2026-12-13)
Reran wang_orbits.c independently (same 496 / 710); checked packing, RREF canonical form, generators, union-find:
no bugs. Confirmed the IsDecomp reading and the contragredient argument. Findings: no Critical; 3 High (RR
"equivalent" should be "implied by"; Tomar defs only as printed in Check.out, instances/port not inspected; port
identity with RR's deposit unverified), 3 Medium (counts ≠ representatives; sample coverage gaps omitted; "Lean-stated"
should be "paper-stated"), 2 Low (private `main` + `#k1top`; wording on replay, C1, check_closure). All fixed above.
Reviewer also confirmed all quoted numbers against VERIFICATION.md.
