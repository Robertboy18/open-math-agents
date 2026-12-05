import OMAStatements.S_mo_105250

theorem OMA.solution : type_of% @OMA.S_mo_105250.main := by
  intro R _ _ _ _ F G _ _ _ _ k I q
  rw [← Ideal.map_pow, Ideal.mem_quotient_iff_mem_sup, sup_comm]
