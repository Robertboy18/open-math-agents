import OMAStatements.S_arxiv_2103_07435

open Filter
open scoped InnerProductSpace Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_07435.main := by
  intro H _ _ _ e he P hP hweak f
  let h : H := f - ⟪e, f⟫_ℝ • e
  have horth : ⟪e, h⟫_ℝ = 0 := by
    simp [h, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
  have hsq : Tendsto (fun j => ‖P j h‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa [ContinuousLinearMap.adjoint_inner_right, horth, real_inner_self_eq_norm_sq]
      using hweak h h
  have hn : Tendsto (fun j => ‖P j h‖) atTop (𝓝 (0 : ℝ)) := by
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using
      ((Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsq)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa [h, map_sub, map_smul, hP] using hn
