import OMAStatements.S_mo_304469

theorem OMA.solution : type_of% @OMA.S_mo_304469.main := by
  intro X _ μ ν φ hφ f
  rw [hφ.integral_comp' f, ← hφ.measure_preimage_equiv Set.univ, Set.preimage_univ]
