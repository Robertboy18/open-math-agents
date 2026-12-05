import OMAStatements.S_mo_339591

theorem OMA.solution : type_of% @OMA.S_mo_339591.main := by
  intro a₀ ha
  refine ⟨fun t => a₀ - 4 * t, fun _ => 2 / a₀, by simp, rfl, ?_⟩
  intro t ht0 ht
  have hpos : 0 < a₀ - 4 * t := by linarith
  have hda : HasDerivAt (fun s : ℝ => a₀ - 4 * s) (-2 * 2) t := by
    have h : HasDerivAt (fun s : ℝ => a₀ - 4 * s) (-(4 * 1)) t :=
      ((hasDerivAt_id' t).const_mul (4 : ℝ)).const_sub a₀
    exact h.congr_deriv (by norm_num)
  refine ⟨hpos, hda, ?_, ?_, ?_⟩
  · have h0 : -OMA.S_mo_339591.Q (2 / a₀) (2 / a₀) (2 / a₀) = 0 := by
      unfold OMA.S_mo_339591.Q; ring
    simp only [h0]
    exact hasDerivAt_const t (2 / a₀)
  · have h := (hasDerivAt_const t (2 : ℝ)).div hda hpos.ne'
    refine h.congr_deriv ?_
    unfold OMA.S_mo_339591.Q
    field_simp
    ring
  · intro htp
    show 2 / a₀ < 2 / (a₀ - 4 * t)
    exact div_lt_div_of_pos_left (by norm_num) hpos (by linarith)
