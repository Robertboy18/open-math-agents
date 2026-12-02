import OMAStatements.S_mo_423839

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423839.main) := by
  intro h
  obtain ⟨a, b, hab⟩ := h 1 0 0 (by decide) (by decide) (by decide) (0, 0, 1) (by decide)
  have hz := congrArg (fun t : ℤ × ℤ × ℤ => t.2.2) hab
  simpa using hz
