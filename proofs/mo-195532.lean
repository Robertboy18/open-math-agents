import OMAStatements.S_mo_195532

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195532.main) := by
  intro h
  have h01 := h 0 1
  simp at h01
