import OMAStatements.S_mo_235641

theorem OMA.solution : type_of% @OMA.S_mo_235641.main := by
  intro I J K _ _ _ p q A C B h k
  calc
    _ = ∑ j, ∑ i, p i * A i j * B j k := Finset.sum_comm
    _ = ∑ j, ∑ i, q i * C i j * B j k := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, ← Finset.sum_mul, h j]
    _ = _ := Finset.sum_comm
