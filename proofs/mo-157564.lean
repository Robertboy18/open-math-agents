import OMAStatements.S_mo_157564

theorem OMA.solution : type_of% @OMA.S_mo_157564.main := by
  intro a σ h
  have ha : Summable a := Summable.of_norm h
  exact ⟨(Equiv.summable_iff σ).2 ha, Equiv.tsum_eq σ a⟩
