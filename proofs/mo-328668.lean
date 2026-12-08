import OMAStatements.S_mo_328668

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328668.main) := by
  intro h
  obtain ⟨D, hD⟩ := h (Fin 2 → ZMod 2)
  have h1 := hD (LinearMap.proj 0) (LinearMap.proj 1) (![1, 0] + ![0, 1])
  have h2 := hD (LinearMap.proj 0) (LinearMap.proj 1) ![1, 0]
  have h3 := hD (LinearMap.proj 0) (LinearMap.proj 1) ![0, 1]
  rw [map_add, h2, h3] at h1
  revert h1
  simp
