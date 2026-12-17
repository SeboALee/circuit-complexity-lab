-- Audit (circuit-complexity-lab): our own transcription of Aaronson–Ambainis Conjecture 6
-- (arXiv:0911.0996v3), written from the printed conjecture with our own helper definitions,
-- then closed by the authors' theorem. If the authors' `PrintedConjecture` differed from our
-- reading (other cube encoding, other flip, other normalisation of variance/influence, other
-- bound), `exact` below would fail to typecheck.
namespace AuditAA

/-- p evaluated at the 0/1 point X (true = 1, false = 0). -/
noncomputable def ev01 {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (X : Fin N → Bool) : ℝ :=
  MvPolynomial.eval (fun i => if X i then (1 : ℝ) else 0) p

/-- Uniform expectation over {0,1}^N. -/
noncomputable def E01 {N : ℕ} (g : (Fin N → Bool) → ℝ) : ℝ :=
  (∑ X : Fin N → Bool, g X) / 2 ^ N

/-- Bit flip, written independently of `Function.update`. -/
def flipBit {N : ℕ} (X : Fin N → Bool) (i : Fin N) : Fin N → Bool :=
  fun k => if k = i then !X i else X k

theorem flipBit_eq {N : ℕ} (X : Fin N → Bool) (i : Fin N) :
    flipBit X i = Function.update X i (!X i) := by
  funext k
  exact (Function.update_apply X i (!X i) k).symm

/-- Var[p] = E[(p - E p)^2]. -/
noncomputable def var01 {N : ℕ} (p : MvPolynomial (Fin N) ℝ) : ℝ :=
  E01 (fun X => (ev01 p X - E01 (fun Y => ev01 p Y)) ^ 2)

/-- Inf_i[p] = E[(p(X) - p(X^i))^2] (Aaronson–Ambainis normalisation, no factor 1/4). -/
noncomputable def inf01 {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (i : Fin N) : ℝ :=
  E01 (fun X => (ev01 p X - ev01 p (flipBit X i)) ^ 2)

theorem conj6_exp7 :
    ∀ (N d : ℕ) (p : MvPolynomial (Fin N) ℝ), p.totalDegree ≤ d →
      (∀ X, ev01 p X ∈ Set.Icc (0 : ℝ) 1) →
      ∀ ε : ℝ, 0 < ε → ε ≤ var01 p →
      ∃ i : Fin N, (ε / (d : ℝ)) ^ 7 ≤ inf01 p i := by
  intro N d p hd hb ε hε hv
  obtain ⟨i, hi⟩ := AaronsonAmbainis.aaronson_ambainis N d p hd (fun X => hb X) ε hε hv
  refine ⟨i, ?_⟩
  unfold inf01
  simp only [flipBit_eq]
  exact hi

end AuditAA

#print axioms AuditAA.conj6_exp7
