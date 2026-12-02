import OMAStatements.S_mo_491277

open MeasureTheory BoxIntegral

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_491277.main := by
  intro n A _ hnull B _
  let f : (Fin n → ℝ) → ℝ := fun _ => 1
  have hb : ∃ C : ℝ, ∀ x ∈ Box.Icc B, ‖A.indicator f x‖ ≤ C := by
    refine ⟨1, ?_⟩
    intro x _
    by_cases hx : x ∈ A <;> simp [Set.indicator, hx, f]
  have hf : ContinuousOn f (interior A) := continuousOn_const
  have hc : ∀ᵐ x ∂(MeasureTheory.volume : Measure (Fin n → ℝ)),
      ContinuousAt (A.indicator f) x := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx
    exact hf.continuousAt_indicator hx
  exact BoxIntegral.integrable_of_bounded_and_ae_continuous
    (I := B) (f := A.indicator f) IntegrationParams.Riemann hb MeasureTheory.volume hc
