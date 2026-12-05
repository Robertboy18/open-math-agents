import OMAStatements.S_mo_126697

theorem OMA.solution : type_of% @OMA.S_mo_126697.main := by
  rintro p hp ⟨f⟩
  have h1 : ((p : ZMod p)) = 0 := ZMod.natCast_self p
  have h2 : ((p : ℕ) : ZMod (p ^ 2)) = 0 := by
    rw [← map_natCast f p, h1, map_zero]
  rw [ZMod.natCast_eq_zero_iff] at h2
  have h3 := Nat.le_of_dvd hp.pos h2
  have h4 := hp.two_le
  nlinarith
