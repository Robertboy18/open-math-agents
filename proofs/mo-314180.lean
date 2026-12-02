import OMAStatements.S_mo_314180

theorem OMA.solution : type_of% @OMA.S_mo_314180.main := by
  rintro ⟨f, hf, h⟩
  obtain ⟨C, hC⟩ : BddAbove (f '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.bddAbove_image hf.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt (max C (1 : ℝ))
  have hCn : C < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have h1 : 1 < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hZ : (n : ℤ) ≠ 0 := by
    exact_mod_cast hn0.ne'
  have hx : 1 / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · apply (div_le_iff₀ hn0).2
      linarith
  have hbound : f (1 / (n : ℝ)) ≤ C := hC ⟨_, hx, rfl⟩
  have heq := h (n : ℤ) 1 hZ isCoprime_one_right
  have heq' : f (1 / (n : ℝ)) = Real.sqrt ((n : ℝ)^2 + 1) := by
    simpa using heq
  rw [heq'] at hbound
  have hlow : (n : ℝ) ≤ Real.sqrt ((n : ℝ)^2 + 1) :=
    Real.le_sqrt_of_sq_le (by linarith)
  exact (not_le_of_gt hCn) (hlow.trans hbound)
