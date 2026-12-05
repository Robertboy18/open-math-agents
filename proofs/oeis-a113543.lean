import OMAStatements.S_oeis_a113543

open OMA.S_oeis_a113543

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a113543.main) := by
  intro h
  have hn : ¬ IsA113543 0 := by
    intro ha
    exact not_squarefree_zero ha.1
  have ht : SquareTriangular 0 :=
    ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
  have he := h 0
  simp [countUpTo, Finset.range_one, Finset.filter_singleton, hn, ht] at he
