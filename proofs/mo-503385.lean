import OMAStatements.S_mo_503385

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_503385.main := by
  intro 𝕜 _ E _ _ x l hw hn
  have hr : Tendsto (fun n => RCLike.re (inner 𝕜 l (x n))) atTop
      (nhds (RCLike.re (inner 𝕜 l l))) :=
    (RCLike.continuous_re.tendsto _).comp (hw (innerSL 𝕜 l))
  rw [inner_self_eq_norm_sq] at hr
  have hc : Tendsto
      (fun n => ‖x n‖ ^ 2 - 2 * RCLike.re (inner 𝕜 l (x n)) + ‖l‖ ^ 2)
      atTop (nhds (‖l‖ ^ 2 - 2 * ‖l‖ ^ 2 + ‖l‖ ^ 2)) :=
    ((hn.pow 2).sub (tendsto_const_nhds.mul hr)).add tendsto_const_nhds
  have he (n : ℕ) : ‖x n - l‖ ^ 2 =
      ‖x n‖ ^ 2 - 2 * RCLike.re (inner 𝕜 l (x n)) + ‖l‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := 𝕜), inner_re_symm (𝕜 := 𝕜) (x n) l]
  have hz : ‖l‖ ^ 2 - 2 * ‖l‖ ^ 2 + ‖l‖ ^ 2 = 0 := by ring
  have hs : Tendsto (fun n => ‖x n - l‖ ^ 2) atTop (nhds 0) := by
    simpa only [he, hz] using hc
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt
