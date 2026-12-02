import OMAStatements.S_mo_134452

theorem OMA.solution : type_of% @OMA.S_mo_134452.main := by
  intro n A B e h
  have h2 : Units.map (Matrix.detMonoidHom (n := Fin n) (R := ℂ)) (A * B * A⁻¹ * B⁻¹) = 1 := by
    simp only [map_mul, map_inv]
    rw [mul_comm (Units.map Matrix.detMonoidHom A)]
    simp
  have h3 := congrArg Units.val h2
  rw [Units.coe_map, h] at h3
  simpa [Matrix.det_diagonal] using h3
