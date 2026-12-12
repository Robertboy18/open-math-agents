import OMAStatements.S_mo_363030

open OMA.S_mo_363030

theorem OMA.solution : type_of% @OMA.S_mo_363030.main := by
  intro n m x _ hx hx'
  have hs : |(if m < 0 then (1 : ℝ) else (-1 : ℝ)^m.natAbs)| = 1 := by
    split <;> simp [abs_pow]
  have hf : 0 ≤ normFactor n m.natAbs * Real.sqrt ((1-x^2)^m.natAbs) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  dsimp only [L]
  rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg hf]
  apply mul_le_mul_of_nonneg_left _ hf
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  have hc : 0 ≤ c n m.natAbs j := by
    unfold c
    positivity
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg hc, abs_of_nonneg hx]
  calc
    _ ≤ c n m.natAbs j * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx hx') hc
    _ = _ := mul_one _
