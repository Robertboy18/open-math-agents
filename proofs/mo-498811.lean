import OMAStatements.S_mo_498811

open MeasureTheory Set Real intervalIntegral
open OMA.S_mo_498811

theorem OMA.solution : type_of% @OMA.S_mo_498811.main := by
  intro N hN
  have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hn : (N : ℝ) ≠ 0 := ne_of_gt hpos
  have hc : Continuous (wave N) := by
    unfold wave
    fun_prop
  have hr : ∀ t : ℝ, wave N t ∈ Ico (0 : ℝ) 1 := by
    intro t
    constructor
    · unfold wave
      linarith [Real.neg_one_le_cos ((2 * Real.pi * N) * t)]
    · unfold wave
      linarith [Real.cos_le_one ((2 * Real.pi * N) * t)]
  have hpre : (wave N) ⁻¹' Ico (0 : ℝ) 1 = univ := eq_univ_of_forall hr
  have hm : occupation N (Ico 0 1) = 1 := by
    rw [occupation, Measure.map_apply hc.measurable measurableSet_Ico, hpre,
      Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num
  have hs : Real.sin (2 * Real.pi * N) = 0 := by
    simpa [mul_comm (2 * Real.pi) (N : ℝ)] using Real.sin_nat_mul_two_pi_sub 0 N
  have hcos : (∫ t in (0 : ℝ)..1, Real.cos ((2 * Real.pi * N) * t)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left Real.cos (by positivity : 2 * Real.pi * (N : ℝ) ≠ 0),
      integral_cos]
    simp [hs]
  have hdiv : Continuous (fun t : ℝ => Real.cos ((2 * Real.pi * N) * t) / 4) := by fun_prop
  have hi : (∫ t in (0 : ℝ)..1, wave N t) = 1 / 2 := by
    unfold wave
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (hdiv.intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_div, hcos]
    norm_num
  have him : (∫ x, x ∂occupation N) = 1 / 2 := by
    rw [occupation, MeasureTheory.integral_map (f := fun x : ℝ => x)
      hc.aemeasurable aestronglyMeasurable_id]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hi
    exact hi
  have hv : valueRule N = 1 / 2 := by simp [valueRule, hm]
  have hw (k : ℕ) : wave N ((k : ℝ) / N) = 3 / 4 := by
    have he : (2 * Real.pi * N) * ((k : ℝ) / N) = k * (2 * Real.pi) := by
      field_simp
      <;> ring
    rw [wave, he, Real.cos_nat_mul_two_pi]
    norm_num
  have ht : timeRule N = 3 / 4 := by
    simp only [timeRule, hw, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    <;> ring
  refine ⟨hc, hr, hm, hi, him, hv, ht, ?_, ?_⟩ <;> rw [hi] <;> norm_num [hv, ht]
