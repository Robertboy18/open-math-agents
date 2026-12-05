import OMAStatements.S_mo_381331

open Real

lemma OMA.S_mo_381331.exists_radius :
    ∃ r : ℝ, 1 < r ∧ r < π ∧ sin r + r * cos r = 0 := by
  have hc : ContinuousOn (fun r : ℝ => sin r + r * cos r) (Set.Icc (π / 2) π) := by
    fun_prop
  have hle : π / 2 ≤ π := by linarith [pi_pos]
  have hmem : (0 : ℝ) ∈ Set.Icc ((fun r : ℝ => sin r + r * cos r) π)
      ((fun r : ℝ => sin r + r * cos r) (π / 2)) := by
    constructor
    · simp only [sin_pi, cos_pi]; linarith [pi_pos]
    · simp only [sin_pi_div_two, cos_pi_div_two]; norm_num
  obtain ⟨r, ⟨h1, h2⟩, hr⟩ := intermediate_value_Icc' hle hc hmem
  have hr' : sin r + r * cos r = 0 := hr
  refine ⟨r, by linarith [pi_gt_three], ?_, hr'⟩
  rcases lt_or_eq_of_le h2 with h | h
  · exact h
  · exfalso
    rw [h] at hr'
    simp only [sin_pi, cos_pi] at hr'
    linarith [pi_pos]

lemma OMA.S_mo_381331.R_circle (r θ : ℝ) (hr : 0 < r) (h0 : sin r + r * cos r = 0) :
    OMA.S_mo_381331.R (r * cos θ, r * sin θ, 0) =
      (-(sin r / (r + sin r * cos r) * (r * sin θ)),
        sin r / (r + sin r * cos r) * (r * cos θ), 0) := by
  have hs : sqrt ((r * cos θ) ^ 2 + (r * sin θ) ^ 2) = r := by
    have : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * cos_sq_add_sin_sq θ
    rw [this, sqrt_sq hr.le]
  simp only [OMA.S_mo_381331.R]
  rw [hs, if_neg hr.ne', h0, zero_div]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show -(r * sin θ * sin r) / (r + sin r * cos r) = _
    ring
  · show r * cos θ * sin r / (r + sin r * cos r) = _
    ring

theorem OMA.solution : type_of% @OMA.S_mo_381331.main := by
  obtain ⟨r, hr1, hrpi, h0⟩ := OMA.S_mo_381331.exists_radius
  have hr : 0 < r := by linarith
  have hS : 0 < sin r := sin_pos_of_pos_of_lt_pi hr hrpi
  have hD : 0 < r + sin r * cos r := by
    nlinarith [sin_sq_add_cos_sq r, sq_nonneg (sin r + cos r)]
  have hω : 0 < sin r / (r + sin r * cos r) := div_pos hS hD
  generalize hωd : sin r / (r + sin r * cos r) = ω at hω
  refine ⟨fun t => (r * cos (ω * t), r * sin (ω * t), 0), 2 * π / ω,
    div_pos (by linarith [pi_pos]) hω, ?_, ?_, ?_⟩
  · intro t
    have hR := OMA.S_mo_381331.R_circle r (ω * t) hr h0
    rw [hωd] at hR
    show HasDerivAt _ (OMA.S_mo_381331.R (r * cos (ω * t), r * sin (ω * t), 0)) t
    rw [hR]
    have hlin : HasDerivAt (fun y : ℝ => ω * y) (ω * 1) t := (hasDerivAt_id' t).const_mul ω
    have h1 : HasDerivAt (fun y : ℝ => r * cos (ω * y)) (-(ω * (r * sin (ω * t)))) t :=
      (((hasDerivAt_cos (ω * t)).comp t hlin).const_mul r).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ => r * sin (ω * y)) (ω * (r * cos (ω * t))) t :=
      (((hasDerivAt_sin (ω * t)).comp t hlin).const_mul r).congr_deriv (by ring)
    exact h1.prodMk (h2.prodMk (hasDerivAt_const t (0 : ℝ)))
  · intro t
    have : ω * (t + 2 * π / ω) = ω * t + 2 * π := by
      field_simp
    simp only [this, cos_add_two_pi, sin_add_two_pi]
  · refine ⟨π / ω, fun h => ?_⟩
    have h1 := congrArg Prod.fst h
    have : ω * (π / ω) = π := by field_simp
    simp only [this, cos_pi, mul_zero, cos_zero] at h1
    linarith
