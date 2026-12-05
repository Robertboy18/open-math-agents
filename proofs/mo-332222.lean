import OMAStatements.S_mo_332222

theorem OMA.solution : type_of% @OMA.S_mo_332222.main := by
  intro K _ H2 _ _ cl h
  by_contra hp
  have hpos : 0 < ringChar K := Nat.pos_of_ne_zero hp
  have hcl : cl ((ringChar K : ℕ) : ℤ) = 0 := by
    have e1 : cl ((ringChar K : ℕ) : ℤ) = (ringChar K) • cl 1 := by
      rw [← map_nsmul]
      simp
    rw [e1, ← Nat.cast_smul_eq_nsmul K, ringChar.Nat.cast_ringChar, zero_smul]
  have hinj := (h (ringChar K) hpos).1
  have : (0 : K) = 1 := hinj (by simp only [hcl, smul_zero])
  exact zero_ne_one this
