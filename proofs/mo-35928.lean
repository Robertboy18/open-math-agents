import OMAStatements.S_mo_35928

theorem OMA.solution : type_of% @OMA.S_mo_35928.main := by
  intro x y hx hy
  have hs : 0 < x + y := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ hs (by norm_num : (0:ℝ) < 2)]
    nlinarith [sq_nonneg (x - y)]
  · rw [div_eq_div_iff hs.ne' (by norm_num : (2:ℝ) ≠ 0)]
    constructor
    · intro h
      have h2 : (x - y) ^ 2 = 0 := by nlinarith
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
      linarith
    · rintro rfl
      ring
