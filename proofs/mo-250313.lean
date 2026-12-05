import OMAStatements.S_mo_250313

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250313.main) := by
  intro h
  have key := h 2 (le_refl 2) 2 {((2 : ℕ), (1 : ℂˣ))} {((2 : ℕ), (-1 : ℂˣ))}
    (by
      refine ⟨?_, ?_⟩
      · intro t ht
        rw [Multiset.mem_singleton] at ht
        subst ht
        exact ⟨by norm_num, le_refl 2⟩
      · simp)
    (by
      refine ⟨?_, ?_⟩
      · intro t ht
        rw [Multiset.mem_singleton] at ht
        subst ht
        exact ⟨by norm_num, le_refl 2⟩
      · simp)
    (by
      funext i
      have hi : i.val = 0 := by omega
      simp [OMA.S_mo_250313.drinfeld, hi, Multiset.filter_singleton])
  rw [Multiset.singleton_inj, Prod.ext_iff] at key
  have h2 := congrArg (fun u : ℂˣ => (u : ℂ)) key.2
  norm_num at h2
