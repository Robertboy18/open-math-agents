import OMAStatements.S_mo_479292

open MeasureTheory Filter Topology AddCircle
open OMA.S_mo_479292

lemma singleton_dir_porous {α : ℝ} (hα : 0 < α) :
    DirPorous α ({0} : Set UnitAddCircle) := by
  have ht : Tendsto (fun x : ℝ => x ^ α) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using (Real.continuous_rpow_const hα.le).tendsto 0
  have hev : ∀ᶠ x : ℝ in 𝓝 0, x ^ α < 1 / 2 :=
    ht.eventually_lt_const (by norm_num)
  obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨min d (1/2), lt_min hd (by norm_num), ?_⟩
  intro θ hθ ε hε hsmall
  have hθ' : θ = 0 := hθ
  subst θ
  obtain ⟨hed, heh⟩ := lt_min_iff.mp hsmall
  have hp := hd' ε (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε] using hed)
  have hp' : 0 ≤ ε ^ α := Real.rpow_nonneg hε.le _
  refine ⟨ε, ε + ε ^ α, by linarith, by linarith, by linarith, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    rintro x ⟨t, ht, rfl⟩ hx
    have ht0 : 0 < t := lt_of_lt_of_le hε ht.1
    have ht1 : t < 1 := by linarith [ht.2]
    have hz : (t : UnitAddCircle) = 0 := hx
    exact ht0.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico (show t ∈ Set.Ico 0 (1 : ℝ) from
      ⟨ht0.le, ht1⟩)).mp hz)
  · have hm : (ε : UnitAddCircle) ∈ arc ε (ε + ε ^ α) :=
      ⟨ε, ⟨le_rfl, by linarith⟩, rfl⟩
    refine (Metric.infDist_le_dist_of_mem hm).trans ?_
    rw [dist_zero_left, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (by norm_num)).2
      (by simpa [abs_of_pos hε] using heh.le), abs_of_pos hε]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479292.main) := by
  rintro ⟨α, hα, _, φ, _, hφ, h⟩
  obtain ⟨C, hC⟩ := h (Measure.dirac 0) inferInstance {0} isClosed_singleton
    (singleton_dir_porous hα) (by simp [Measure.dirac_apply])
  have hC' : ∀ᶠ n in atTop, 1 ≤ C * φ n := by
    simpa [integral_dirac, fourier_eval_zero] using hC
  have ht : Tendsto (fun n => C * φ n) atTop (𝓝 0) := by
    simpa using hφ.const_mul C
  obtain ⟨n, hn, hn'⟩ := (hC'.and (ht.eventually_lt_const zero_lt_one)).exists
  exact (not_lt_of_ge hn) hn'
