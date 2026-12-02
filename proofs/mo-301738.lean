import OMAStatements.S_mo_301738

theorem OMA.solution : type_of% @OMA.S_mo_301738.main := by
  intro f a b hab hf ha hb
  exact intermediate_value_Icc hab hf (show (0 : ℝ) ∈ Set.Icc (f a) (f b) from ⟨ha, hb⟩)
