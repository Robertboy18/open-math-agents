import OMAStatements.S_mo_315400

theorem OMA.solution : type_of% @OMA.S_mo_315400.main := by
  intro L T _ _ v s hvs z
  refine ⟨z.comp v, ⟨fun t ht => by simp [ht], fun x => by simp [hvs]⟩, ?_⟩
  rintro μ ⟨h1, h2⟩
  ext t
  have hk : v ((s (v t))⁻¹ * t) = 1 := by
    rw [map_mul, map_inv, hvs, inv_mul_cancel]
  have ht : t = s (v t) * ((s (v t))⁻¹ * t) := by
    rw [mul_inv_cancel_left]
  have : μ t = z (v t) := by
    rw [ht, map_mul, h2, h1 _ hk, mul_one, ← ht]
  simp [this]
