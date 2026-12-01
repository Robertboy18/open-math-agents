import OMAStatements.S_mo_412023

theorem OMA.solution : type_of% @OMA.S_mo_412023.main := by
  intro G _ k hk x
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h : derivedSeries G (m + 1) = ⊥ := by
    rw [derivedSeries_succ, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro a _
    rw [Subgroup.mem_centralizer_iff]
    intro b _
    exact mul_comm b a
  rw [h, Subgroup.mem_bot]
