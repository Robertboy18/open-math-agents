import OMAStatements.S_arxiv_2501_00344

open OMA.S_arxiv_2501_00344 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00344.main := by
  intro τ hτ
  have hν : 0 < nu τ := by
    unfold nu
    have : (0:ℝ) < max 1 (Real.log τ) := lt_of_lt_of_le one_pos (le_max_left _ _)
    exact one_div_pos.mpr (Real.rpow_pos_of_pos this _)
  have hc : 0 < (nu τ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hν _
  refine ⟨?_, ?_⟩
  · unfold profile
    rw [mul_zero, zero_add, ← Real.rpow_mul hν.le]
    norm_num
  · intro x hx
    have hu : 0 < (3 / 2 : ℝ) * x + (nu τ) ^ (3 / 2 : ℝ) := by positivity
    have h1 : HasDerivAt (fun y : ℝ => (3 / 2 : ℝ) * y + (nu τ) ^ (3 / 2 : ℝ)) (3 / 2) x := by
      simpa using ((hasDerivAt_id x).const_mul (3 / 2 : ℝ)).add_const ((nu τ) ^ (3 / 2 : ℝ))
    have h2 := h1.rpow_const (p := (2 / 3 : ℝ)) (Or.inl hu.ne')
    have h3 := h2.sub_const (nu τ)
    show HasDerivAt (fun y : ℝ => ((3 / 2 : ℝ) * y + (nu τ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) - nu τ) _ x
    refine h3.congr_deriv ?_
    have e1 : nu τ + profile τ x = ((3 / 2 : ℝ) * x + (nu τ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
      unfold profile; ring
    rw [e1, Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le, one_div, ← Real.rpow_neg hu.le]
    have e2 : (2 / 3 : ℝ) - 1 = -(2 / 3 * (1 / 2)) := by norm_num
    rw [e2]
    ring
