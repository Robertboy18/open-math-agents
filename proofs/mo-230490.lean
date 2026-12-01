import OMAStatements.S_mo_230490

theorem OMA.solution : type_of% @OMA.S_mo_230490.main := by
  intro K inst a x y ha
  constructor
  · intro h
    have hx : x ≠ 0 := by
      intro hx0
      exact ha (by simpa [hx0] using h.symm)
    refine ⟨hx, (eq_div_iff hx).2 ?_⟩
    simpa [mul_comm] using h
  · rintro ⟨hx, hy⟩
    simpa [mul_comm] using (eq_div_iff hx).1 hy
