import OMAStatements.S_mo_116687

theorem OMA.solution : type_of% @OMA.S_mo_116687.main := by
  intro p _ a b
  by_cases h : a = b
  · subst b
    have hs : (Finset.univ.filter fun x : ZMod p => a - x = 0 ∧ a - x = 0) = {a} := by
      ext x
      simp [sub_eq_zero, eq_comm]
    rw [hs]
    simp
  · have hs : (Finset.univ.filter fun x : ZMod p => a - x = 0 ∧ b - x = 0) = ∅ := by
      ext x
      constructor
      · intro hx
        obtain ⟨_, ha, hb⟩ := Finset.mem_filter.mp hx
        exact (h ((sub_eq_zero.mp ha).trans (sub_eq_zero.mp hb).symm)).elim
      · simp
    simp [hs, h]
