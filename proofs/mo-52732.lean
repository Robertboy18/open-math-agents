import OMAStatements.S_mo_52732

open MeasureTheory BoxIntegral OMA.S_mo_52732

theorem OMA.solution : type_of% @OMA.S_mo_52732.main := by
  intro f _ hf
  change IntegrableOn f (Box.Icc unitSquare) volume at hf
  have hbox : IntegrableOn f (unitSquare : Set (Fin 2 → ℝ)) volume :=
    hf.mono_set Box.coe_subset_Icc
  change HasIntegral unitSquare IntegrationParams.Henstock f BoxAdditiveMap.volume
    (∫ x in Box.Icc unitSquare, f x)
  rw [← setIntegral_congr_set (f := f) (Box.coe_ae_eq_Icc unitSquare)]
  exact hbox.hasBoxIntegral IntegrationParams.Henstock rfl
