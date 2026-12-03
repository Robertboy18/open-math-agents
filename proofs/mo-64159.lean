import OMAStatements.S_mo_64159

theorem OMA.solution : type_of% @OMA.S_mo_64159.main := by
  intro x y h1 h2
  have hx : x = 1 := sub_eq_zero.mp h2
  subst hx
  have hy2 : y ^ 2 = 0 := by linear_combination h1
  have hy : y = 0 := pow_eq_zero_iff two_ne_zero |>.mp hy2
  subst hy
  exact ⟨rfl, rfl, by ring⟩
