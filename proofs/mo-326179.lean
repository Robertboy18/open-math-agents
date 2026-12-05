import OMAStatements.S_mo_326179

theorem OMA.solution : type_of% @OMA.S_mo_326179.main := by
  intro K _ L _ _ S _ _ D η h1 h2 h3 t X Y
  simp only [LinearMap.add_apply, LinearMap.smul_apply, h1, h2, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, smul_sub, h3 X Y]
  module
