import OMAStatements.S_mo_421938

theorem OMA.solution : type_of% @OMA.S_mo_421938.main := by
  intro x y t hx hy ht
  refine ⟨?_, ?_⟩
  · simp
  · have h4 : (0:ℝ) < 4 * t := by positivity
    have hs : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
    have hlt : -(x + y) ^ 2 / (4 * t) < -(x - y) ^ 2 / (4 * t) := by
      rw [div_lt_div_iff_of_pos_right h4]
      nlinarith [mul_pos hx hy]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr hlt)) hs
