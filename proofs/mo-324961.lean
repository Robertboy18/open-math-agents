import OMAStatements.S_mo_324961

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_324961.main) := by
  intro h
  have hN : OMA.S_mo_324961.NaturalOnH0 0 1 1 := by
    intro a
    simp [OMA.S_mo_324961.comp, OMA.S_mo_324961.scale, OMA.S_mo_324961.scalar]
  obtain ⟨s, hs, hx⟩ := h 0 1 1 hN
  subst hs
  have h2 := congrArg Prod.snd (hx (0, 1))
  simp [OMA.S_mo_324961.comp, OMA.S_mo_324961.scale, OMA.S_mo_324961.scalar] at h2
