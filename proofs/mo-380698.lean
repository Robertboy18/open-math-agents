import OMAStatements.S_mo_380698

theorem OMA.solution : type_of% @OMA.S_mo_380698.main := by
  intro X inst
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩
    rfl
  · rintro ⟨a, b⟩
    constructor
    · intro h
      exact congrArg (fun p : X × X => p.2) h
    · intro h
      change a = b at h
      cases h
      rfl
  · exact ⟨{
      toFun := fun x => ⟨(x, x), rfl⟩
      invFun := fun p => p.val.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨a, b⟩, h⟩
        change a = b at h
        cases h
        rfl
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_fst.comp continuous_subtype_val
    }⟩
