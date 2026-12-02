import OMAStatements.S_mo_256555

open OMA.S_mo_256555

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_256555.main) := by
  intro h
  specialize h (1 / 4) (by norm_num) (by norm_num) 1 ∅ {0}
  have hu : (Finset.univ : Finset (Fin 1 → Bool)) =
      {fun _ => false, fun _ => true} := by decide
  have hn : (fun _ : Fin 1 => false) ≠ (fun _ => true) := by decide
  rw [OMA.S_mo_256555.inner, hu] at h
  norm_num [Finset.sum_insert, hn, parity, Fin.prod_univ_one] at h
