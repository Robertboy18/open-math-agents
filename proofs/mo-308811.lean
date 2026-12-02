import OMAStatements.S_mo_308811

open MeasureTheory ProbabilityTheory
open OMA.S_mo_308811

namespace DyadicCounter

def rot (w : Fin 8) : Fin 8 := w + 1

def valF (w : Fin 8) : ℕ := if w = 0 then 6 else 1

def blockN (w : Fin 8) : ℕ := if w.val ≤ 4 then 2 else 1

def good : Finset (Fin 8) := Finset.Icc 1 6

lemma rot_mp : MeasurePreserving rot (uniformOn Set.univ) (uniformOn Set.univ) := by
  refine ⟨measurable_of_finite _, Measure.ext_of_singleton fun x => ?_⟩
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have h : rot ⁻¹' ({x} : Set (Fin 8)) = {x - 1} := by
    ext w
    change w + 1 = x ↔ w = x - 1
    exact eq_sub_iff_add_eq.symm
  rw [h, uniformOn_univ, uniformOn_univ, Measure.count_singleton, Measure.count_singleton]

lemma num_blocks : ∀ (e : Fin 2) (w : Fin 8), w ∈ good →
    2 * 2 ^ blockN w <
      ∑ i ∈ Finset.Ico ((2 * 1 - 1) * 2 ^ blockN w) (2 * 1 * 2 ^ blockN w + e.val),
        valF (rot^[i] w) := by decide

lemma good_sub (e : Fin 2) :
    (good : Set (Fin 8)) ⊆ {w | ENNReal.ofReal 2 <
      maxFun e.val 1 rot (fun x => (valF x : ℝ)) w} := by
  intro w hw
  have hn : 1 ≤ blockN w := by unfold blockN; split <;> decide
  let A (n : ℕ) := ENNReal.ofReal
    (|∑ i ∈ Finset.Ico ((2 * 1 - 1) * 2 ^ n) (2 * 1 * 2 ^ n + e.val),
      (valF (rot^[i] w) : ℝ)| / 2 ^ n)
  change ENNReal.ofReal 2 < ⨆ n : ℕ, ⨆ _ : 1 ≤ n, A n
  refine lt_of_lt_of_le (b := A (blockN w)) ?_ ?_
  · apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).2
    apply (lt_div_iff₀ (by positivity)).2
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    exact_mod_cast num_blocks e w hw
  · exact le_iSup_of_le (blockN w) (le_iSup_of_le hn le_rfl)

lemma fail_met (e : Fin 2) : ¬ MET e.val := by
  intro h
  let μ : Measure (Fin 8) := uniformOn Set.univ
  haveI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hm := h (Fin 8) μ rot rot_mp 1 (by decide)
    (fun w => (valF w : ℝ)) Integrable.of_finite 2 (by norm_num)
  have hg : μ (good : Set (Fin 8)) = 6 / 8 := by
    have hc : good.card = 6 := by decide
    simp [μ, uniformOn_univ, hc]
  have hs : μ ({0} : Set (Fin 8)) = 1 / 8 := by
    simp [μ, uniformOn_univ]
  have hr :
      (∫⁻ u in Set.Ioi (1 : ℝ), μ {w | 2 * u / 2 < |(valF w : ℝ)|}) =
        (1 / 8 : ENNReal) * ENNReal.ofReal (6 - 1) := by
    calc
      _ = ∫⁻ u in Set.Ioi (1 : ℝ), (Set.Iio (6 : ℝ)).indicator
            (fun _ => (1 / 8 : ENNReal)) u := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro u hu
        change 1 < u at hu
        have hu' : 2 * u / 2 = u := by ring
        change μ {w | 2 * u / 2 < |(valF w : ℝ)|} = _
        rw [hu']
        by_cases h6 : u < 6
        · rw [Set.indicator_of_mem (show u ∈ Set.Iio (6 : ℝ) from h6)]
          have heq : {w : Fin 8 | u < |(valF w : ℝ)|} = {0} := by
            ext w
            by_cases hw : w = 0
            · simp [hw, valF, h6]
            · simp [hw, valF, not_lt.mpr hu.le]
          rw [heq, hs]
        · rw [Set.indicator_of_notMem (show u ∉ Set.Iio (6 : ℝ) from h6)]
          have hem : {w : Fin 8 | u < |(valF w : ℝ)|} = ∅ := by
            ext w
            by_cases hw : w = 0 <;> simp [hw, valF, h6, not_lt.mpr hu.le]
          rw [hem, measure_empty]
      _ = _ := by
        rw [lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
          Set.Iio_inter_Ioi, Real.volume_Ioo]
  have bad := (measure_mono (μ := μ) (good_sub e)).trans hm
  rw [hg, hr] at bad
  have hh := ENNReal.toReal_mono (by finiteness) bad
  norm_num [ENNReal.toReal_div, ENNReal.toReal_mul] at hh

end DyadicCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308811.main) := by
  rintro (h | h)
  · exact DyadicCounter.fail_met (1 : Fin 2) h
  · exact DyadicCounter.fail_met (0 : Fin 2) h
