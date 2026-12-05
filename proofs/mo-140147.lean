import OMAStatements.S_mo_140147

lemma mo140147_norm_list_prod (l : List GaussianInt) :
    (l.map (fun π => π.norm.natAbs)).prod = l.prod.norm.natAbs := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.map_cons, List.prod_cons, Zsqrtd.norm_mul, Int.natAbs_mul, ih]

lemma mo140147_norm_mk (a b : ℤ) : (⟨a, b⟩ : GaussianInt).norm = a ^ 2 + b ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

lemma mo140147_coprime (a b : ℤ) (h : IsCoprime a b) : IsCoprime b (a ^ 2 + b ^ 2) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨2 * u * v * a + v ^ 2 * b - u ^ 2 * b, u ^ 2, by linear_combination (u * a + v * b + 1) * huv⟩

lemma mo140147_sqrt (a b : ℤ) (hpos : 0 < a ^ 2 + b ^ 2) (h : IsCoprime b (a ^ 2 + b ^ 2)) :
    ((a : ZMod (a ^ 2 + b ^ 2).natAbs) * (b : ZMod (a ^ 2 + b ^ 2).natAbs)⁻¹) ^ 2 = -1 := by
  have hn : (((a ^ 2 + b ^ 2).natAbs : ℕ) : ℤ) = a ^ 2 + b ^ 2 := Int.natAbs_of_nonneg hpos.le
  have hcast : ((a ^ 2 + b ^ 2 : ℤ) : ZMod (a ^ 2 + b ^ 2).natAbs) = 0 := by
    rw [← hn, Int.cast_natCast, ZMod.natCast_self]
  obtain ⟨u, v, huv⟩ := h
  have h1 : (a : ZMod (a ^ 2 + b ^ 2).natAbs) ^ 2 + (b : ZMod (a ^ 2 + b ^ 2).natAbs) ^ 2 = 0 := by
    push_cast at hcast; exact hcast
  have h3 := congrArg (fun z : ℤ => (z : ZMod (a ^ 2 + b ^ 2).natAbs)) huv
  push_cast at h3
  have h2 : (b : ZMod (a ^ 2 + b ^ 2).natAbs) * (u : ZMod (a ^ 2 + b ^ 2).natAbs) = 1 := by
    linear_combination h3 - (v : ZMod (a ^ 2 + b ^ 2).natAbs) * h1
  rw [ZMod.inv_eq_of_mul_eq_one _ _ _ h2]
  linear_combination (u : ZMod (a ^ 2 + b ^ 2).natAbs) ^ 2 * h1 - ((b : ZMod (a ^ 2 + b ^ 2).natAbs) * u + 1) * h2

lemma mo140147_prime_norm (a b : ℤ) (hab : IsCoprime a b) (π : GaussianInt) (hπ : Prime π)
    (hdvd : π ∣ (⟨a, b⟩ : GaussianInt)) : Nat.Prime π.norm.natAbs := by
  have hN1 : 1 < π.norm.natAbs := by
    have h0 : π.norm.natAbs ≠ 0 := by
      intro h; exact hπ.ne_zero (GaussianInt.norm_eq_zero.mp (Int.natAbs_eq_zero.mp h))
    have h1 : π.norm.natAbs ≠ 1 := by
      intro h; exact hπ.not_isUnit (Zsqrtd.norm_eq_one_iff.mp h)
    omega
  have hπN : π ∣ ((π.norm.natAbs : ℕ) : GaussianInt) := by
    have : ((π.norm.natAbs : ℕ) : GaussianInt) = π * star π := by
      rw [← Zsqrtd.norm_eq_mul_conj]
      have : ((π.norm.natAbs : ℕ) : ℤ) = π.norm := Int.natAbs_of_nonneg (GaussianInt.norm_nonneg π)
      conv_lhs => rw [← Int.cast_natCast, this]
    rw [this]; exact dvd_mul_right _ _
  obtain ⟨p, hp, hπp⟩ : ∃ p : ℕ, p.Prime ∧ π ∣ (p : GaussianInt) := by
    rw [← Nat.prod_primeFactorsList (by omega : π.norm.natAbs ≠ 0), Nat.cast_list_prod] at hπN
    obtain ⟨x, hx, hxd⟩ := (hπ.dvd_prod_iff).mp hπN
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact ⟨q, Nat.prime_of_mem_primeFactorsList hq, hxd⟩
  obtain ⟨τ, hτ⟩ := hπp
  have hnorm : p ^ 2 = π.norm.natAbs * τ.norm.natAbs := by
    have := congrArg (fun z : GaussianInt => z.norm.natAbs) hτ
    simp only [Zsqrtd.norm_natCast, Zsqrtd.norm_mul, Int.natAbs_mul] at this
    rw [← this]; simp [sq]
  have hNdvd : π.norm.natAbs ∣ p ^ 2 := ⟨_, hnorm⟩
  obtain ⟨k, hk, hNk⟩ := (Nat.dvd_prime_pow hp).mp hNdvd
  interval_cases k
  · simp at hNk; omega
  · simpa [hNk] using hp
  · exfalso
    have hτ1 : τ.norm.natAbs = 1 := by
      rw [hNk] at hnorm
      have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
      exact Nat.eq_of_mul_eq_mul_left hp2 (hnorm.symm.trans (mul_one _).symm)
    have hu : IsUnit τ := Zsqrtd.norm_eq_one_iff.mp hτ1
    have hassoc : Associated π (p : GaussianInt) := ⟨hu.unit, by rw [IsUnit.unit_spec]; exact hτ.symm⟩
    have hpg : (p : GaussianInt) ∣ ⟨a, b⟩ := hassoc.symm.dvd.trans hdvd
    have hpg' : ((p : ℤ) : GaussianInt) ∣ ⟨a, b⟩ := by simpa using hpg
    obtain ⟨hpa, hpb⟩ := (Zsqrtd.intCast_dvd _ _).mp hpg'
    have hunit := hab.isUnit_of_dvd' hpa hpb
    rw [Int.isUnit_iff_natAbs_eq] at hunit
    simp at hunit
    exact hp.one_lt.ne' hunit

theorem OMA.solution : type_of% @OMA.S_mo_140147.main := by
  intro a b hgcd hpos
  have hab : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  have hcop := mo140147_coprime a b hab
  have hpos' : (0 : ℤ) < a ^ 2 + b ^ 2 := by linarith
  have hsq := mo140147_sqrt a b hpos' hcop
  have hg0 : (⟨a, b⟩ : GaussianInt) ≠ 0 := by
    intro h
    have := congrArg Zsqrtd.norm h
    rw [mo140147_norm_mk, Zsqrtd.norm_zero] at this
    linarith
  refine ⟨?_, ?_, hcop, hsq⟩
  · obtain ⟨f, hf, hfa⟩ := UniqueFactorizationMonoid.exists_prime_factors _ hg0
    refine ⟨f.toList, fun π hπ => hf π (Multiset.mem_toList.mp hπ), ?_⟩
    rw [Multiset.prod_toList]; exact hfa.symm
  · intro factors hprime hassoc
    have hprod : (factors.map (fun π => π.norm.natAbs)).prod = (a ^ 2 + b ^ 2).natAbs := by
      rw [mo140147_norm_list_prod, ← Zsqrtd.norm_eq_of_associated (by norm_num) hassoc,
        mo140147_norm_mk]
    refine ⟨?_, hprod⟩
    intro p hp
    obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hp
    have hπdvd : π ∣ (⟨a, b⟩ : GaussianInt) := (List.dvd_prod hπ).trans hassoc.symm.dvd
    have hpp := mo140147_prime_norm a b hab π (hprime π hπ) hπdvd
    refine ⟨hpp, ?_⟩
    have hdvd : π.norm.natAbs ∣ (a ^ 2 + b ^ 2).natAbs := hprod ▸ List.dvd_prod hp
    have hsq' : IsSquare (-1 : ZMod (a ^ 2 + b ^ 2).natAbs) := ⟨_, hsq.symm.trans (sq _)⟩
    have h4 := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
      (Nat.mem_primeFactors.mpr ⟨hpp, hdvd, Int.natAbs_ne_zero.mpr hpos'.ne'⟩) hsq'
    rcases hpp.eq_two_or_odd with h2 | h2
    · left; exact h2
    · right; omega
