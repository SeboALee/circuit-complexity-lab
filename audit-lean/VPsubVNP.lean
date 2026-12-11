import Mathlib

/-! Audit sanity check (circuit-complexity-lab, 2026-12-11).
The definitions below are copied VERBATIM from openai/math @ 231fff3d
`lean/ComparatorChallenges/VPVNP.lean` (lines between `namespace Computability...Project`
and its `end`), placed in namespace `AuditVPVNP`. We prove, for those definitions:
  * `vp_le_vnp`     : IsVP p → IsVNP p                (VP ⊆ VNP)
  * `ne_iff_exists` : (IsVP ≠ IsVNP) ↔ ∃ p, IsVNP p ∧ ¬ IsVP p
so the challenge's `≠` is exactly "some VNP family is not in VP", not a weaker statement. -/

namespace AuditVPVNP

open scoped Classical

/-- A table of `s` binary gates computes `p`. Variables and scalars are free, and the
output and later gates may reuse any previously available value. -/
def Computes {F σ : Type*} [Field F] (s : ℕ) (p : MvPolynomial σ F) : Prop :=
  ∃ v : Fin s → MvPolynomial σ F,
    let available (k : ℕ) (x : MvPolynomial σ F) :=
      (∃ j : σ, MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
        ∃ j : Fin s, j.val < k ∧ v j = x
    available s p ∧ ∀ i : Fin s, ∃ a b, available i.val a ∧ available i.val b ∧
      (v i = a + b ∨ v i = a - b ∨ v i = a * b)

/-- A polynomial bound uniform in all sufficiently large indices. -/
def PolynomiallyBounded (f : ℕ → ℕ) : Prop := ∃ A d N : ℕ, ∀ n ≥ N, f n ≤ A * n ^ d

/-- At each index a family has its own finite type of indeterminates. -/
abbrev Family (F : Type*) [Field F] (σ : ℕ → Type) := (n : ℕ) → MvPolynomial (σ n) F

variable {F : Type*} [Field F] {σ : ℕ → Type} [∀ n, Fintype (σ n)]

/-- Arity and total degree grow at most polynomially with the index. -/
def PFamily (p : Family F σ) : Prop :=
  PolynomiallyBounded (fun n => Fintype.card (σ n)) ∧
    PolynomiallyBounded (fun n => (p n).totalDegree)

/-- VP consists of polynomial families computed by polynomial-size exact circuits. -/
def IsVP (p : Family F σ) : Prop :=
  PFamily p ∧ ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n, Computes (s n) (p n)

/-- A VNP family sums a VP verifier over all Boolean assignments to its witness variables. -/
def IsVNP (p : Family F σ) : Prop :=
  PFamily p ∧ ∃ (W : ℕ → Type) (inst : ∀ n, Fintype (W n)) (g : Family F (fun n => σ n ⊕ W n)),
    PolynomiallyBounded (fun n => @Fintype.card _ (inst n)) ∧ IsVP g ∧ ∀ n,
      p n = ∑ y : W n → Bool, MvPolynomial.eval₂Hom MvPolynomial.C
        (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (if y i then 1 else 0))) (g n)

/-! ## Our lemmas (not part of the challenge) -/

/-- Renaming variables preserves circuit size. -/
theorem computes_rename {α β : Type*} (f : α → β) {s : ℕ} {p : MvPolynomial α F}
    (h : Computes s p) : Computes s (MvPolynomial.rename f p) := by
  obtain ⟨v, h⟩ := h
  dsimp only at h
  obtain ⟨hout, hg⟩ := h
  refine ⟨fun i => MvPolynomial.rename f (v i), ?_⟩
  dsimp only
  have key : ∀ (k : ℕ) (x : MvPolynomial α F),
      ((∃ j : α, MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
        ∃ j : Fin s, j.val < k ∧ v j = x) →
      ((∃ j : β, MvPolynomial.X j = MvPolynomial.rename f x) ∨
        (∃ a : F, MvPolynomial.C a = MvPolynomial.rename f x) ∨
        ∃ j : Fin s, j.val < k ∧ MvPolynomial.rename f (v j) = MvPolynomial.rename f x) := by
    rintro k x (⟨j, rfl⟩ | ⟨a, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact Or.inl ⟨f j, by simp⟩
    · exact Or.inr (Or.inl ⟨a, by simp⟩)
    · exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
  refine ⟨key s p hout, fun i => ?_⟩
  obtain ⟨a, b, ha, hb, hop⟩ := hg i
  refine ⟨MvPolynomial.rename f a, MvPolynomial.rename f b, key _ a ha, key _ b hb, ?_⟩
  rcases hop with hop | hop | hop <;> rw [hop]
  · exact Or.inl (map_add (MvPolynomial.rename f) a b)
  · exact Or.inr (Or.inl (map_sub (MvPolynomial.rename f) a b))
  · exact Or.inr (Or.inr (map_mul (MvPolynomial.rename f) a b))

/-- VP ⊆ VNP for the challenge definitions (no witness variables). -/
theorem vp_le_vnp (p : Family F σ) (h : IsVP p) : IsVNP p := by
  obtain ⟨hP, s, hs, hc⟩ := h
  obtain ⟨⟨A₁, d₁, N₁, hb₁⟩, ⟨A₂, d₂, N₂, hb₂⟩⟩ := hP
  refine ⟨⟨⟨A₁, d₁, N₁, hb₁⟩, ⟨A₂, d₂, N₂, hb₂⟩⟩, fun _ => Empty, fun _ => inferInstance,
    fun n => MvPolynomial.rename Sum.inl (p n), ⟨0, 0, 0, fun n _ => ?_⟩,
    ⟨⟨⟨A₁, d₁, N₁, fun n hn => ?_⟩, ⟨A₂, d₂, N₂, fun n hn => ?_⟩⟩, s, hs,
      fun n => computes_rename _ (hc n)⟩, fun n => ?_⟩
  · rw [zero_mul]; exact le_of_eq Fintype.card_eq_zero
  · exact (Fintype.card_congr (Equiv.sumEmpty (σ n) Empty)).trans_le (hb₁ n hn)
  · exact (MvPolynomial.totalDegree_rename_le _ _).trans (hb₂ n hn)
  · first
      | (rw [Fintype.sum_unique, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename,
          Sum.elim_comp_inl, MvPolynomial.eval₂_eta])
      | (simp [MvPolynomial.eval₂_rename, Sum.elim_comp_inl, MvPolynomial.eval₂_eta])

/-- The challenge's `≠` says exactly that some VNP family is outside VP. -/
theorem ne_iff_exists :
    (IsVP : Family F σ → Prop) ≠ IsVNP ↔ ∃ p : Family F σ, IsVNP p ∧ ¬ IsVP p := by
  constructor
  · intro hne
    by_contra hcon
    apply hne
    funext p
    apply propext
    exact ⟨vp_le_vnp p, fun hv => by
      by_contra hn
      exact hcon ⟨p, hv, hn⟩⟩
  · rintro ⟨p, hv, hn⟩ heq
    exact hn ((congrFun heq p).mpr hv)

end AuditVPVNP

#print axioms AuditVPVNP.vp_le_vnp
#print axioms AuditVPVNP.ne_iff_exists
