import OMAStatements.S_mo_262835

theorem OMA.solution : type_of% @OMA.S_mo_262835.main := by
  intro R C _ _ _
  refine ⟨fun B _ _ =>
    MonoidHom.toHomUnitsMulEquiv.symm.toEquiv.trans (MonoidAlgebra.lift R B C), ?_⟩
  intro B D _ _ _ _ f χ
  apply MonoidAlgebra.algHom_ext
  · intro c
    simp only [Equiv.trans_apply, AlgHom.comp_apply, MonoidAlgebra.lift_single, one_smul]
    rfl
  · exact Subsingleton.elim _ _
