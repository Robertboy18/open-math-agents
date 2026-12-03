import OMAStatements.S_mo_382553

theorem OMA.solution : type_of% @OMA.S_mo_382553.main := by
  intro r hr
  have hz : ((r : ℂ)) ∈ Metric.sphere (0 : ℂ) r := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hw : (-(r : ℂ)) ∈ Metric.sphere (0 : ℂ) r := by
    rw [mem_sphere_zero_iff_norm, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have key : ∀ x ∈ Metric.sphere (0 : ℂ) r, ∀ u ∈ Metric.sphere (0 : ℂ) r,
      dist (0 : ℂ) x ≤ dist 0 u := by
    intro x hx u hu
    rw [Metric.mem_sphere] at hx hu
    rw [dist_comm, hx, dist_comm, hu]
  refine ⟨Metric.mem_ball_self hr, (r : ℂ), -(r : ℂ), ?_, hz, hw, key _ hz, key _ hw⟩
  intro h
  have h2 : (r : ℂ) = 0 := by
    have := congrArg (fun t => t + (r : ℂ)) h
    simp only [neg_add_cancel] at this
    linear_combination this / 2
  exact hr.ne' (Complex.ofReal_eq_zero.mp h2)
