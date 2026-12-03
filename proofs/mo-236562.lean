import OMAStatements.S_mo_236562

theorem OMA.solution : type_of% @OMA.S_mo_236562.main := by
  intro X F C h0 hadd hC p
  constructor
  · rintro ⟨c, hc, t, ht⟩
    have h := hadd (-t) t p
    rw [neg_add_cancel, h0, ht, hC c hc] at h
    rw [h]
    exact hc
  · intro hp
    exact ⟨p, hp, 0, h0 p⟩
