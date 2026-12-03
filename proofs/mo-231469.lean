import OMAStatements.S_mo_231469

lemma OMA.h_sq_mo231469 (x : ℝ) : (OMA.S_mo_231469.h x) ^ 2 = 1/2 := by
  unfold OMA.S_mo_231469.h
  split_ifs
  · rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · rw [neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma OMA.int_mo231469 : (∫ x in (0 : ℝ)..1, (OMA.S_mo_231469.h x)^2) = 1/2 := by
  simp_rw [OMA.h_sq_mo231469]
  rw [intervalIntegral.integral_const]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_231469.main := by
  refine ⟨OMA.int_mo231469, ?_⟩
  rw [OMA.int_mo231469]
  norm_num
