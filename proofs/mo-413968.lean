import OMAStatements.S_mo_413968

theorem OMA.solution : type_of% @OMA.S_mo_413968.main := by
  intro c φ hφ ψ
  refine ⟨(differentiable_const _).mul hφ, fun z => ?_⟩
  have h1 : ‖(Real.exp (-c / 2) : ℂ)‖ = Real.exp (-c / 2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h2 : Real.exp c * Real.exp (-c / 2) ^ 2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    rw [show c + ((2 : ℕ) : ℝ) * (-c / 2) = 0 by push_cast; ring, Real.exp_zero]
  show Real.exp c * ‖(Real.exp (-c / 2) : ℂ) * φ z‖ ^ 2 = ‖φ z‖ ^ 2
  rw [norm_mul, h1, mul_pow, ← mul_assoc, h2, one_mul]
