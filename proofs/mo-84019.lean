import OMAStatements.S_mo_84019

theorem OMA.solution : type_of% @OMA.S_mo_84019.main := by
  intro x hx y
  have hs2 : (0:ℝ) ≤ x ^ 2 - 1 := by nlinarith
  have hs : Real.sqrt (x ^ 2 - 1) ^ 2 = x ^ 2 - 1 := Real.sq_sqrt hs2
  have hs0 : 0 ≤ Real.sqrt (x ^ 2 - 1) := Real.sqrt_nonneg _
  constructor
  · intro hy
    subst hy
    have hu : 0 < x + Real.sqrt (x ^ 2 - 1) := by linarith
    refine ⟨Real.log_nonneg (by linarith), ?_⟩
    have hinv : x - Real.sqrt (x ^ 2 - 1) = (x + Real.sqrt (x ^ 2 - 1))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by linear_combination -hs)
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hu, ← hinv]
    ring
  · rintro ⟨hy, hc⟩
    subst hc
    have h1 : Real.cosh y ^ 2 - 1 = Real.sinh y ^ 2 := by
      rw [Real.cosh_sq]; ring
    rw [h1, Real.sqrt_sq (Real.sinh_nonneg_iff.2 hy), Real.cosh_add_sinh, Real.log_exp]
