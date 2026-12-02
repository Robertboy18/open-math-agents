import OMAStatements.S_mo_202645

theorem OMA.solution : type_of% @OMA.S_mo_202645.main := by
  intro x hx
  have hxq : (x : ℚ) ≠ 0 := by exact_mod_cast hx
  have hn : (2 : ℕ) ^ padicValInt 2 x ≤ x.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hx) pow_padicValNat_dvd
  have hq : (2 : ℚ) ^ padicValInt 2 x ≤ (x.natAbs : ℚ) := by
    exact_mod_cast hn
  apply not_lt_of_ge
  rw [padicNorm.eq_zpow_of_nonzero hxq, padicValRat.of_int, zpow_neg,
    zpow_natCast, ← div_eq_mul_inv]
  apply (one_le_div₀ (by positivity)).2
  simpa only [Nat.cast_natAbs, Int.cast_abs, Nat.cast_ofNat] using hq
