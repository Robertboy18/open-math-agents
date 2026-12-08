import OMAStatements.S_oeis_a350036

open OMA.S_oeis_a350036

lemma a350036_nonzero {n p : ℕ} (hn : 0 < n) (hlt : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro h
  have := Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).1 h)
  omega

lemma a350036_large {k p : ℕ} (hk : 4 ≤ k) (hp : p.Prime)
    (he : 82 * p = 3 ^ (4 * k) + 1) : p % (8 * k) = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hbound : 3 ^ 6 ≤ (3 : ℕ) ^ (4 * k) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at hbound
  have hlt : 3 < p := by omega
  have hn3 : (3 : ZMod p) ≠ 0 :=
    a350036_nonzero (n := 3) (by decide) hlt
  have hn2 : (2 : ZMod p) ≠ 0 :=
    a350036_nonzero (n := 2) (by decide) (by omega)
  have hx : (3 : ZMod p) ^ (4 * k) + 1 = 0 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) he.symm
    simpa using h
  have hx' : (3 : ZMod p) ^ (4 * k) = -1 := by
    exact eq_neg_of_add_eq_zero_left hx
  have hpow : (3 : ZMod p) ^ (8 * k) = 1 := by
    rw [show 8 * k = (4 * k) * 2 by omega, pow_mul, hx']
    norm_num
  let d := orderOf (3 : ZMod p)
  have hd : (3 : ZMod p) ^ d = 1 := pow_orderOf_eq_one _
  obtain ⟨r, hr⟩ := orderOf_dvd_of_pow_eq_one hpow
  change 8 * k = d * r at hr
  have hdpos : 0 < d := by
    by_contra! h
    have hz : d = 0 := by omega
    rw [hz, zero_mul] at hr
    omega
  have hr1 : r = 1 := by
    by_contra h
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hr
      omega
    have hr2 : r ≠ 2 := by
      intro h2
      rw [h2] at hr
      have hde : 4 * k = d := by omega
      rw [hde, hd] at hx
      exact hn2 (by simpa only [one_add_one_eq_two] using hx)
    have h3r : 3 ≤ r := by omega
    have h3d := Nat.mul_le_mul_left d h3r
    have hdk : d + 5 ≤ 4 * k := by omega
    have hsmall : (3 : ℕ) ^ (d + 5) ≤ 3 ^ (4 * k) :=
      Nat.pow_le_pow_right (by decide) hdk
    rw [pow_add] at hsmall
    norm_num at hsmall
    have hpos : 1 < (3 : ℕ) ^ d := by
      simpa using (Nat.pow_lt_pow_right (by decide : 1 < (3 : ℕ)) hdpos)
    have hs : (3 : ℕ) ^ d < p := by omega
    have hm : 3 ^ d % p = 1 % p :=
      (ZMod.natCast_eq_natCast_iff' (3 ^ d) 1 p).1 (by simpa using hd)
    rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (by omega : 1 < p)] at hm
    omega
  rw [hr1, mul_one] at hr
  have hdiv : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hn3
  rw [← hr] at hdiv
  obtain ⟨t, ht⟩ := hdiv
  have heq : p = 1 + (8 * k) * t := by omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a350036.main := by
  intro k hk p hp hdiv
  obtain ⟨ha, hb⟩ := hk
  have heq := ((Nat.dvd_prime hb).1 hdiv).resolve_left hp.ne_one
  have he : 82 * p = 81 ^ k + 1 := by
    rw [heq, Nat.mul_comm, Nat.div_mul_cancel ha]
  by_cases h : 4 ≤ k
  · apply a350036_large h hp
    rw [pow_mul]
    norm_num
    exact he
  · have hl : k ≤ 3 := by omega
    interval_cases k <;> norm_num at he ⊢ <;> omega
