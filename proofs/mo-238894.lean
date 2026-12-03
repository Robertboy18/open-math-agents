import OMAStatements.S_mo_238894

theorem OMA.solution : type_of% @OMA.S_mo_238894.main := by
  intro p hp hp'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    unfold OMA.S_mo_238894.transition
    split_ifs <;> linarith
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_two, OMA.S_mo_238894.transition]
  · intro j
    fin_cases j <;> simp [Fin.sum_univ_two, OMA.S_mo_238894.transition] <;> ring
  · simp [Fin.sum_univ_two, OMA.S_mo_238894.transition]
    ring
