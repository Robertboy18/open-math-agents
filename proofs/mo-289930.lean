import OMAStatements.S_mo_289930

open MeasureTheory

namespace OMA.Disproof_mo_289930

noncomputable def a : ENNReal := ENNReal.ofReal (1/3)
noncomputable def b : ENNReal := ENNReal.ofReal (2/3)

noncomputable def P : Measure Bool := a • Measure.dirac false + b • Measure.dirac true

open Classical in
lemma P_apply (S : Set Bool) :
    P S = (if false ∈ S then a else 0) + (if true ∈ S then b else 0) := by
  simp only [P, Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply,
    Set.indicator_apply, Pi.one_apply]
  split_ifs <;> simp

lemma hab : a + b = 1 := by
  unfold a b
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

instance : IsProbabilityMeasure P := ⟨by rw [P_apply]; simp [hab]⟩

lemma a_ne_zero : a ≠ 0 := by
  unfold a
  rw [Ne, ENNReal.ofReal_eq_zero]
  norm_num

lemma a_ne_b : a ≠ b := by
  unfold a b
  rw [Ne, ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)]
  norm_num

lemma a_le_b : a ≤ b := ENNReal.ofReal_le_ofReal (by norm_num)

lemma mem_of_P_eq (S : Set Bool) (h : P S = a) : false ∈ S := by
  by_contra hf
  rw [P_apply, if_neg hf, zero_add] at h
  split_ifs at h with ht
  · exact a_ne_b h.symm
  · exact a_ne_zero h.symm

end OMA.Disproof_mo_289930

open OMA.Disproof_mo_289930 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289930.main) := by
  intro h
  have hdom : ∀ x : ℝ, P {ω | x < cond ω (1:ℝ) 2} ≤ P {ω | x < cond ω (2:ℝ) 1} := by
    intro x
    rw [P_apply, P_apply]
    simp only [Set.mem_setOf_eq, cond_true, cond_false]
    rcases lt_or_ge x 1 with h1 | h1
    · have h2 : x < 2 := by linarith
      simp [h1, h2]
    · rcases lt_or_ge x 2 with h2 | h2
      · have h1' : ¬ x < 1 := not_lt.2 h1
        simp [h1', h2, a_le_b]
      · have h1' : ¬ x < 1 := not_lt.2 h1
        have h2' : ¬ x < 2 := not_lt.2 h2
        simp [h1', h2']
  obtain ⟨N, hN, X', Y', Z, hX', hY', hZ, hmX, hmY, hc⟩ :=
    h Bool P (fun ω => cond ω 1 2) (fun ω => cond ω 2 1)
      (measurable_of_countable _) (measurable_of_countable _)
      (by intro ω; cases ω <;> norm_num) (by intro ω; cases ω <;> norm_num) hdom
  have hfN : false ∉ N := by
    intro hf
    have h0 : P {false} = 0 := measure_mono_null (Set.singleton_subset_iff.2 hf) hN
    rw [P_apply] at h0
    simp at h0
    exact a_ne_zero h0
  have hX2 : X' false = 2 := by
    have : (P.map X') {2} = (P.map (fun ω : Bool => cond ω (1:ℝ) 2)) {2} := by rw [hmX]
    rw [MeasureTheory.Measure.map_apply hX' (measurableSet_singleton _),
      MeasureTheory.Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)] at this
    have hX : P ((fun ω : Bool => cond ω (1:ℝ) 2) ⁻¹' {2}) = a := by
      rw [P_apply]; norm_num
    simpa using mem_of_P_eq _ (this.trans hX)
  have hY1 : Y' false = 1 := by
    have : (P.map Y') {1} = (P.map (fun ω : Bool => cond ω (2:ℝ) 1)) {1} := by rw [hmY]
    rw [MeasureTheory.Measure.map_apply hY' (measurableSet_singleton _),
      MeasureTheory.Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)] at this
    have hY : P ((fun ω : Bool => cond ω (2:ℝ) 1) ⁻¹' {1}) = a := by
      rw [P_apply]; norm_num
    simpa using mem_of_P_eq _ (this.trans hY)
  obtain ⟨hz, hy⟩ := hc false hfN
  rw [hX2, hY1] at hy
  linarith
