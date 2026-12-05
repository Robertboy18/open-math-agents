import OMAStatements.S_mo_487358

theorem OMA.solution : type_of% @OMA.S_mo_487358.main := by
  refine ⟨⟨Sum.inl ()⟩, ⟨_, rfl⟩, ?_⟩
  rintro ⟨s, hs⟩
  rcases s with u | e
  · simp [OMA.S_mo_487358.l, OMA.S_mo_487358.r] at hs
  · exact e.elim
