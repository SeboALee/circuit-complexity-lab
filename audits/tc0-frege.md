# Audit: Uniform subexponential TC⁰-Frege refutations of CNFs (Uezato & Sonoda)

**Claim (main theorem, `thm_main_strong_depth`):** there are C₀ and C(·) such that every unsatisfiable
CNF F (n variables, L literal occurrences) has a PTK refutation of depth ≤ 4546 and size
≤ 2^(C₀·sparseExponent(L)) · (|F|+2)^C₀, and for width ≤ k also ≤ 2^(C(k)·g_k(n)) · (|F|+2)^C(k), with
sparseExponent(L) = L / log₂log₂(L+4). Caveat: the L-bound beats the trivial 2^n·poly refutation only for
sparse CNFs (L ≲ n·log log L / C₀); for dense CNFs it is weaker than trivial. The width bound 2^(C(k)·g_k(n))
is o(n) in the exponent but purely asymptotic (see §2). Uniform versions (Theorems A/B): one Turing machine outputs such a
refutation within the same time bound.
**Source:** arXiv:2612.06123; Lean development github.com/shosonoda/lean-cs, `tc0-subexp/`, audited at
public main cf28672 ("Publish 7629f2d", 4 Dec 2026), Lean 4.35.0, Mathlib v4.35.0; ~295k lines, 517 files.
Comparator challenge `comparator/Challenge.lean` (310 lines, 21 theorems) over definition modules
`TC0SubExp.Defs` + `TC0SubExp.Uniform.Defs` (~4k lines).
Prior check: authors' own Comparator run (2026-12-04) at **development commit 92cd523, not the public
commit**; Lean default kernel only; macOS with fake-landrun (no sandbox). No second kernel; no outside replay.
**Status: audit complete (2026-12-09). Verdict: CONFIRMED as formally stated by two independent kernels
(Lean `--fresh` and nanoda) at the public commit, with material size caveats (§2). Not peer review.**

## 1. Statement faithfulness (in progress — main theorem and proof system read)
- `PTK` (Defs/PTK.lean) is the Buss–Clote threshold sequent calculus: rules ax (A ⇒ A), top, bot
  (Tʲ of fewer than j formulas on the left), struct (weakening/contraction/exchange via list subset),
  negL/negR, cut, andL/andR, orL/orR (as Tᵐ_m and T¹_m), thrL/thrR (Tʲ⁺¹(q::p) split into Tʲ⁺¹(p) and
  q ∧ Tʲ(p)). Every rule is a local, mechanically checkable inference; no global "derive anything
  unsatisfiable" rule. Checked soundness of thrL/thrR by hand. ✓
- `IsDerivation`: each line is a clause sequent of F or the conclusion of one rule instance whose
  premises occur EARLIER (dag-like, standard Frege). `Refutation F`: such a derivation ending in the
  empty sequent. ✓
- Size = total number of symbol occurrences over all lines (+1 per line), a threshold connective with its
  indices counted as one symbol (standard); depth = max formula depth over all lines (negations count). ✓
  Note: thresholds j > list length are constant false, so the one-symbol convention hides no information.
- `thm_ptk_sound` (in the challenge) makes refutation non-vacuous: a PTK refutation implies unsatisfiable.
- CNF: literals evaluate as expected (`ofLit (v,true) = var v`, `(v,false) = neg (var v)`), clause sequents
  are ⇒ (OR of literals), `Satisfiable` ranges over all assignments Fin n → Bool; `encLength` includes n. ✓
- Bounds: sparseExponent(L) ≤ L; g_k(n) = o(n) (`thm_g_little_o` in the challenge). Not trivially large. ✓
- Uniform statements: machine chosen before F (uniform); `∀ i, Finite (Γ i)` closes Mathlib FinTM2's
  looseness (same fix as OpenAI's UGC statement); time = TM2 steps; input encodes n in unary. ✓
- `thm_main : MainTheorem` is `∀ A : ArithPackage, MainTheoremFor A` with A unused — vacuous if ArithPackage
  is empty; do not cite it. `thm_main_explicit` / `thm_main_strong_depth` have no such hypothesis. 
- Not machine-checked: the authors' remark that PTK's rule variants (multi-formula struct, thrL/thrR forms)
  are polynomially equivalent to textbook TC⁰-Frege; plausible, unformalized.
- **Adversarial review (subagent, 2026-12-09): no fatal flaw; definitions match the informal claim.**

## 2. Findings so far
- **Documentation inconsistency (minor):** `Uniform/Compile/Laws.lean` module doc says 19 laws are
  "reported holes (`sorry` …)" and that `arithPackageGen` "is not a result before they are filled", but
  the file contains no `sorry` token outside comments (every `sorry` match in TC0SubExp/ is inside a
  comment). Apparently a stale docstring; the axiom check below is authoritative.
- **Public vs checked commit:** the authors' Comparator record names development commit 92cd523, while the
  public repo exposes a published snapshot (main cf28672 = "Publish 7629f2d"). We audit the public one.
  **Closed 2026-12-10:** our own `lake --no-cache comparator --config=comparator/config.json --paranoid`
  on the public commit cf28672 (run 48462704157, Lean 4.35.0, bubblewrap sandbox) printed "Your solution
  is okay!": statement match against the authors' challenge, standard axioms, accepted by Lean paranoid,
  lean4lean, nanoda, con-leche (74,804 decls, --verified), con-ron (74,804) and Lean default. 2 h 49 min.
  (A first attempt, run 48451385926, ran out of runner disk; a tooling problem, fixed.)
- Paper says depth 4546; the library proves 4544 for the width form (stronger; noted by the authors).
- **Size caveat (material, like the 3-SAT audit):** the reviewer computed g_k(n)/n: below 1 for all n only
  when k = 2; for k = 3 only once n + 16 > 2^(2^18); for k = 4 for no ℓ_n ≤ 80. With unknown constants
  C₀, C(k), the width bound is a purely asymptotic statement with no effect at any physically meaningful n.
  The L-bound helps only for sparse CNFs.

## 3. Machine checks — PASSED (Actions run 48408087181, 2026-12-09, ubuntu-latest, 2 cores)
- Pinned files: Challenge.lean sha256 443353dc…14d6, Solution.lean a0e9ec1b…8f61, config.json 1e16a9f0…81d5.
- Source scan: the 2 "axiom" and 1 "native_decide" regex hits are all inside comments/docstrings
  (Uniform/Cert/Rename.lean:15, Uniform/Compile/TT.lean:9, ArithImpl/CRTTest.lean:7); 17 `sorry` mentions in
  TC0SubExp/ are comments; 22 in comparator/ are the challenge's intended placeholders.
- `lake build Challenge Solution`: 9,578 jobs, 1 h 53 min, 6.3 GB.
- `collectAxioms` on all 21 Comparator theorems: only [propext, Classical.choice, Quot.sound]
  (cor_derive_unsat: [propext, Quot.sound]).
- Planted-false-theorem control on v4.35.0: `leanchecker --fresh NegImportA` exit 1 (rejected).
- `leanchecker --fresh AuditTC0` (full closure incl. Mathlib): exit 0, 42 min, 6.6 GB.
- lean4export (v4.35.0 tag) of the 21 theorems' closure: 1,080,157,431 bytes, sha256 5a7d20d7…359f.
- **nanoda @7aa17cf: "Checked 76943 declarations with no errors", exit 0, 3.5 min**; control export of the
  planted false theorem → panic "assertion failed: self.def_eq(u, v)", exit 101 (rejected).
This is the first second-kernel and first outside replay of this development that we found.

## 4. Significance
Proof complexity: bounded-depth threshold Frege refutations of every unsatisfiable CNF of size
2^O(L / log log L). Upper bound (proofs exist), not a lower bound; does not separate anything.
Super-polynomial lower bounds for TC⁰-Frege remain open; this result does not bear on NP vs coNP or P vs NP.
Novelty versus prior proof-complexity literature: not checked (known constant-depth Frege lower bounds are
of the form 2^(n^ε), so no conflict as far as the reviewer knows).
