import OMAStatements.S_mo_306963

lemma OMA.mo_306963_inner {n : ℕ} (p q : OMA.S_mo_306963.V n) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : inner ℝ p q = 0) (s t : ℝ) :
    inner ℝ (OMA.S_mo_306963.arc p q s) (OMA.S_mo_306963.arc p q t) = Real.cos (t - s) := by
  have hqp : inner ℝ q p = 0 := by rw [real_inner_comm]; exact hpq
  have h1 : inner ℝ p p = 1 := by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have h2 : inner ℝ q q = 1 := by rw [real_inner_self_eq_norm_sq, hq]; norm_num
  unfold OMA.S_mo_306963.arc
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hpq, hqp, h1, h2]
  rw [Real.cos_sub]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_306963.main := by
  intro n _ p hp
  refine ⟨?_, ?_⟩
  · ext q
    simp only [Set.mem_setOf_eq, OMA.S_mo_306963.pd]
    rw [Real.arccos_eq_pi_div_two, abs_eq_zero]
  · intro q hq hd
    have hpq : inner ℝ p q = 0 := by
      unfold OMA.S_mo_306963.pd at hd
      rwa [Real.arccos_eq_pi_div_two, abs_eq_zero] at hd
    refine ⟨by simp [OMA.S_mo_306963.arc], by simp [OMA.S_mo_306963.arc], ?_, ?_, ?_⟩
    · intro t
      have h := OMA.mo_306963_inner p q hp hq hpq t t
      rw [real_inner_self_eq_norm_sq, sub_self, Real.cos_zero] at h
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h]; norm_num)
    · intro s t hs hst ht
      unfold OMA.S_mo_306963.pd
      rw [OMA.mo_306963_inner p q hp hq hpq s t,
        abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩),
        Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])]
    · intro t ht
      unfold OMA.S_mo_306963.pd
      exact lt_of_le_of_lt (Real.arccos_le_pi_div_two.2 (abs_nonneg _)) ht
