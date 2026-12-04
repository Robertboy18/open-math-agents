import OMAStatements.S_mo_220938

theorem OMA.solution : type_of% @OMA.S_mo_220938.main := by
  intro n
  have h := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom] at h
  exact_mod_cast h
