import OMAStatements.S_mo_427816

theorem OMA.solution : type_of% @OMA.S_mo_427816.main := by
  intro K _ _ p
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨q, hq⟩ := hp
    obtain ⟨s, hs⟩ := hr
    exact ⟨q + s, by rw [map_add, hq, hs]⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n + 1) (a / ((n : K) + 1)), ?_⟩
    rw [Polynomial.derivative_monomial_succ, div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero n)]
