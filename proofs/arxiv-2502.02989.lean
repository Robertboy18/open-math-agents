import OMAStatements.S_arxiv_2502_02989

open Filter Set MeasureTheory
open scoped Topology

lemma OMA.aux_2502_02989 (S : ℝ → ℝ) (e z M : ℝ) (hz : 0 < z)
    (h : Tendsto (fun r : ℝ => S r / r ^ e) (𝓝[>] 0) (𝓝 M)) :
    (fun r => S (z * r) - z ^ e * S r) =o[𝓝[>] 0] (fun r => r ^ e) := by
  have hmap : Tendsto (fun r : ℝ => z * r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h0 : Tendsto (fun r : ℝ => z * r) (𝓝 0) (𝓝 (z * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hz hr
  have h1 : Tendsto (fun r : ℝ => S (z * r) / (z * r) ^ e) (𝓝[>] 0) (𝓝 M) := h.comp hmap
  have h2 : Tendsto (fun r => z ^ e * (S (z * r) / (z * r) ^ e) - z ^ e * (S r / r ^ e))
      (𝓝[>] 0) (𝓝 (z ^ e * M - z ^ e * M)) := (h1.const_mul _).sub (h.const_mul _)
  rw [sub_self] at h2
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : (0 : ℝ) < r := hr
    have h3 : (0 : ℝ) < r ^ e := Real.rpow_pos_of_pos hr' e
    have hz' : (0 : ℝ) < z ^ e := Real.rpow_pos_of_pos hz e
    rw [Real.mul_rpow hz.le hr'.le]
    field_simp
  · filter_upwards [self_mem_nhdsWithin] with r hr h0
    have hr' : (0 : ℝ) < r := hr
    exact absurd h0 (Real.rpow_pos_of_pos hr' e).ne'

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02989.main := by
  intro n Ω d z M _ _ _ _ _ hz _ h
  exact OMA.aux_2502_02989 (OMA.S_arxiv_2502_02989.sausageVolume Ω) _ z M hz h
