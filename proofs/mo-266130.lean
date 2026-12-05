import OMAStatements.S_mo_266130

theorem OMA.solution : type_of% @OMA.S_mo_266130.main := by
  intro n hn
  have hn0 : (n : ℤ) ≠ 0 := by omega
  letI : Fact (1 < n) := ⟨by omega⟩
  refine ⟨LinearMap.mulLeft ℤ (n : ℤ), (Int.castAddHom (ZMod n)).toIntLinearMap,
    inferInstance, ?_, ?_, ?_, ?_⟩
  · intro a b h
    change (n : ℤ) * a = (n : ℤ) * b at h
    exact mul_left_cancel₀ hn0 h
  · intro x
    change (x : ZMod n) = 0 ↔ ∃ a : ℤ, (n : ℤ) * a = x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, ha.symm⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, ha.symm⟩
  · exact ZMod.intCast_surjective
  · intro hfree
    have hz : (n : ℤ) • (1 : ZMod n) = 0 := by
      simp [zsmul_eq_mul, ZMod.natCast_self]
    exact one_ne_zero ((smul_eq_zero_iff_right hn0).mp hz)
