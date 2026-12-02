import OMAStatements.S_mo_300704

theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by
  intro A _ x y
  refine ⟨?_, ?_, ?_⟩
  · rw [Prod.ext_iff]
    constructor
    · rintro ⟨h1, _⟩
      have h1' : -y = x := h1
      rw [← h1', neg_neg]
    · intro h
      subst h
      exact ⟨neg_neg x, rfl⟩
  · rw [neg_neg, neg_neg]
  · intro a b h
    exact (Prod.ext_iff.mp h).1
