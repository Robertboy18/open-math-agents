import OMAStatements.S_mo_235103

theorem OMA.solution : type_of% @OMA.S_mo_235103.main := by
  intro f a b _ hf ha
  constructor
  · intro h t ht
    by_contra hneg
    have hlt : f t < 0 := lt_of_le_of_ne (not_lt.mp hneg) (h t ht)
    have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl ht.2
    have hivt := intermediate_value_Icc' ht.1 (hf.mono hsub)
    obtain ⟨c, hc, hc0⟩ := hivt ⟨hlt.le, ha.le⟩
    exact h c (hsub hc) hc0
  · intro h t ht
    exact ne_of_gt (h t ht)
