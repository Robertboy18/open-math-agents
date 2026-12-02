import OMAStatements.S_mo_486512

open OMA.S_mo_486512

theorem OMA.solution : type_of% @OMA.S_mo_486512.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro d m n ⟨a, b, rfl⟩ ⟨c, e, rfl⟩
    refine ⟨((a : ℤ) * c - (d : ℤ) * b * e).natAbs, a * e + b * c, ?_⟩
    apply Int.ofNat_inj.mp
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
    ring
  · intro m x y _ hm hxy p _ hpm
    have hs := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime
      (show m = x ^ 2 + y ^ 2 by simpa using hm) hxy
    simpa only [OMA.S_mo_486512.Rep, one_mul] using
      Nat.eq_sq_add_sq_of_isSquare_mod_neg_one (ZMod.isSquare_neg_one_of_dvd hpm hs)
  · have sf (p : ℕ) (hp : p.Prime) : Squarefree p := (Nat.prime_iff.mp hp).squarefree
    refine ⟨sf 5 (by decide), ?_, 1, 1, by decide, by decide, 2, by decide, by decide, ?_⟩
    · change Squarefree (2 * 3 : ℕ)
      exact (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
        ⟨sf 2 (by decide), sf 3 (by decide)⟩
    · rintro ⟨a, b, h⟩
      cases b with
      | succ b => ring_nf at h <;> omega
      | zero =>
        cases a with
        | zero => norm_num at h
        | succ a =>
          cases a with
          | zero => norm_num at h
          | succ a => ring_nf at h <;> omega
