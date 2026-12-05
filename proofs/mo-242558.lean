import OMAStatements.S_mo_242558

noncomputable def mo242558F (t : ℝ) : ℝ :=
  1 / 3 * Real.log (1 + t) - 1 / 6 * Real.log (t ^ 2 - t + 1)
    + 1 / Real.sqrt 3 * Real.arctan ((2 * t - 1) / Real.sqrt 3)

lemma mo242558_hasDerivAt (t : ℝ) (ht : -1 < t) :
    HasDerivAt mo242558F (1 / (1 + t ^ 3)) t := by
  have h1 : (1 + t) ≠ 0 := by linarith
  have h2 : t ^ 2 - t + 1 ≠ 0 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have h2' : 0 < t ^ 2 - t + 1 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 3 ≠ 0 := by positivity
  have hA : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
    simpa using (hasDerivAt_id t).const_add 1
  have hB : HasDerivAt (fun x : ℝ => x ^ 2 - x + 1) (2 * t - 1) t := by
    have := ((hasDerivAt_pow 2 t).sub (hasDerivAt_id' t)).add_const 1
    exact this.congr_deriv (by norm_num)
  have hC : HasDerivAt (fun x : ℝ => (2 * x - 1) / Real.sqrt 3) (2 / Real.sqrt 3) t := by
    have := (((hasDerivAt_id' t).const_mul 2).sub_const 1).div_const (Real.sqrt 3)
    exact this.congr_deriv (by ring)
  have hF : HasDerivAt mo242558F
      (1 / 3 * (1 / (1 + t)) - 1 / 6 * ((2 * t - 1) / (t ^ 2 - t + 1)) +
        1 / Real.sqrt 3 * (1 / (1 + ((2 * t - 1) / Real.sqrt 3) ^ 2) * (2 / Real.sqrt 3))) t :=
    (((hA.log h1).const_mul (1 / 3)).sub ((hB.log h2).const_mul (1 / 6))).add
      ((hC.arctan).const_mul (1 / Real.sqrt 3))
  refine hF.congr_deriv ?_
  have h3 : (1 + t ^ 3) ≠ 0 := by
    have : 1 + t ^ 3 = (1 + t) * (t ^ 2 - t + 1) := by ring
    rw [this]; exact mul_ne_zero h1 h2
  have h4 : 1 + ((2 * t - 1) / Real.sqrt 3) ^ 2 = 4 * (t ^ 2 - t + 1) / 3 := by
    rw [div_pow, hs]; ring
  rw [h4]
  have h5 : 1 / Real.sqrt 3 * (1 / (4 * (t ^ 2 - t + 1) / 3) * (2 / Real.sqrt 3))
      = 1 / (2 * (t ^ 2 - t + 1)) := by
    field_simp
    rw [hs]
    ring
  rw [h5]
  have h6 : 1 + t ^ 3 = (1 + t) * (t ^ 2 - t + 1) := by ring
  rw [h6]
  have hq0 := h2
  generalize hq : t ^ 2 - t + 1 = q at hq0 ⊢
  field_simp
  rw [← hq]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_242558.main := by
  show ∫ t in (0 : ℝ)..1, 1 / (1 + t ^ 3) =
    Real.pi / (3 * Real.sqrt 3) + 1 / 3 * Real.log 2
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt mo242558F (1 / (1 + x ^ 3)) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    exact mo242558_hasDerivAt x (by linarith [hx.1])
  have hint : IntervalIntegrable (fun x : ℝ => 1 / (1 + x ^ 3)) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have : 0 ≤ x ^ 3 := pow_nonneg hx.1 3
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 3 := by positivity
  have hat : Real.arctan (1 / Real.sqrt 3) = Real.pi / 6 := by
    rw [← Real.tan_pi_div_six]
    apply Real.arctan_tan <;> linarith [Real.pi_pos]
  unfold mo242558F
  have e1 : (2 * (1 : ℝ) - 1) / Real.sqrt 3 = 1 / Real.sqrt 3 := by norm_num
  have e0 : (2 * (0 : ℝ) - 1) / Real.sqrt 3 = -(1 / Real.sqrt 3) := by ring
  rw [e1, e0, Real.arctan_neg, hat]
  norm_num
  field_simp
  ring
