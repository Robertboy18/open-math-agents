import OMAStatements.S_mo_300153

theorem OMA.solution : type_of% @OMA.S_mo_300153.main := by
  intro K V _ _ _ _ s hs T hT hsemi hP
  obtain ⟨a, ha⟩ := hs
  obtain ⟨P, hP⟩ := hP
  have key : ∀ v : V, T v = v → v = 0 := by
    intro v hv
    have h1 : a • v ∈ P := P.smul_mem a ((hP v).2 hv)
    have h2 := (hP _).1 h1
    rw [hsemi, hv] at h2
    have h3 : (s a - a) • v = 0 := by rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.1 h3 with h | h
    · exact absurd (sub_eq_zero.1 h) ha
    · exact h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have fix : ∀ w : V, w + T w = 0 := fun w => key _ (by rw [map_add, hT w, add_comm])
  have hTv : T v = -v := by
    have h4 := fix v
    rw [add_comm] at h4
    exact eq_neg_of_add_eq_zero_left h4
  have h5 := hsemi a v
  rw [hTv, smul_neg] at h5
  have h6 := fix (a • v)
  rw [h5, ← sub_eq_add_neg, sub_eq_zero] at h6
  have h3 : (s a - a) • v = 0 := by rw [sub_smul, ← h6, sub_self]
  rcases smul_eq_zero.1 h3 with h | h
  · exact ha (sub_eq_zero.1 h)
  · exact hv h
