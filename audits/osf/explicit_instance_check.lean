-- Term-level check that the PathSelection instance inside greedyCost is the bound `selection`
-- (not the global priority-100 canonicalPathSelection). If the instance in the authors' statements
-- were the global one, these `example`-style copies with an explicit `@greedyCost selection` would
-- fail to typecheck (a bound variable is not defeq to a fixed constant).
open OnlineSteinerForest in
theorem AuditOSF.lower_explicit :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ K : ℕ,
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → ℝ)
        (requests : List (Fin n × Fin n))
        (feasible : ∀ q ∈ requests, G.Reachable q.1 q.2),
        (∀ e ∈ G.edgeSet, 0 < c e) ∧ max K 3 ≤ requests.length ∧
        0 < optimum G c requests feasible ∧
        ∀ selection : PathSelection.{0},
          c₀ * optimum G c requests feasible * Real.log requests.length *
            Real.log (Real.log requests.length) ≤
              @greedyCost selection (Fin n) _ _ G c requests feasible :=
  OnlineSteinerForest.lower_bound

open OnlineSteinerForest in
theorem AuditOSF.upper_explicit :
    ∃ C : ℝ, 0 < C ∧ ∀ (selection : PathSelection.{0}) (n : ℕ) (G : SimpleGraph (Fin n))
      (c : Sym2 (Fin n) → ℝ) (requests : List (Fin n × Fin n))
      (feasible : ∀ q ∈ requests, G.Reachable q.1 q.2),
      (∀ e ∈ G.edgeSet, 0 < c e) → 1 ≤ requests.length →
      @greedyCost selection (Fin n) _ _ G c requests feasible ≤
        C * optimum G c requests feasible * Real.log (2 * requests.length) *
          Real.log (Real.log (4 * requests.length)) :=
  OnlineSteinerForest.upper_bound

#print axioms AuditOSF.lower_explicit
#print axioms AuditOSF.upper_explicit
