import OMAStatements.S_mo_365521
lemma OMA.mo365521_key {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w : E) (h : 0 < inner ℝ v w) (s t : ℝ) (hs : 0 ≤ s) (hst : s < t) :
    ‖v + s • w‖ < ‖v + t • w‖ := by
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    real_inner_comm v w, conj_trivial]
  have h1 := mul_pos (sub_pos.2 hst) h
  have h2 := mul_nonneg (mul_nonneg (sub_nonneg.2 hst.le) (add_nonneg hs (hs.trans hst.le)))
    (real_inner_self_nonneg (x := w))
  nlinarith [h1, h2]

lemma OMA.mo365521_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) (h : dist c (midpoint ℝ a b) < dist a b / 2) :
    0 < inner ℝ (c - b) (a - c) := by
  rw [dist_eq_norm, dist_eq_norm, midpoint_eq_smul_add, invOf_eq_inv] at h
  have e1 : c - (2 : ℝ)⁻¹ • (a + b) = (2 : ℝ)⁻¹ • ((c - b) - (a - c)) := by module
  have e2 : a - b = (c - b) + (a - c) := by abel
  rw [e1, e2, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at h
  have h' : ‖(c - b) - (a - c)‖ < ‖(c - b) + (a - c)‖ := by linarith
  have := pow_lt_pow_left₀ h' (norm_nonneg _) (two_ne_zero)
  rw [norm_add_sq_real, norm_sub_sq_real] at this
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_365521.main := by
  intro n a b c h s hs t ht hst
  have hi := OMA.mo365521_inner a b c h
  have key := OMA.mo365521_key (c - b) (a - c) hi s t hs.1 hst
  have e : ∀ r : ℝ, dist b (AffineMap.lineMap c a r) = ‖(c - b) + r • (a - c)‖ := by
    intro r
    rw [dist_eq_norm, ← norm_neg, AffineMap.lineMap_apply]
    congr 1
    simp only [vsub_eq_sub, vadd_eq_add]
    abel
  simp only [e]
  exact key
