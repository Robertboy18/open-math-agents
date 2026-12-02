import OMAStatements.S_mo_282457

lemma reg_bez (m n : ℕ) :
    ∃ u v : ℤ, (m.gcd n : ℤ) = m * u + n * v := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    by_cases hm : m = 0
    · subst m
      exact ⟨0, 1, by simp⟩
    · obtain ⟨s, t, he⟩ := ih (n % m) (Nat.mod_lt _ (by omega)) m
      have he' := congrArg (fun q : ℕ => (q : ℤ)) (Nat.mod_add_div n m)
      simp only [Int.natCast_add, Int.natCast_mul] at he'
      refine ⟨t - (n / m : ℕ) * s, s, ?_⟩
      rw [Nat.gcd_rec, he]
      have hmod : ((n % m : ℕ) : ℤ) = n - m * ((n / m : ℕ) : ℤ) := by omega
      rw [hmod]
      grind

lemma reg_bez_prime (p : ℕ) (hp : p.Prime) (d : ℤ) (hd : ¬(p : ℤ) ∣ d) :
    ∃ u v : ℤ, (p : ℤ) * u + d * v = 1 := by
  have hc := hp.coprime_iff_not_dvd.mpr (fun h => hd (Int.natCast_dvd.mpr h))
  obtain ⟨u, v, hb⟩ := reg_bez p d.natAbs
  rw [hc.gcd_eq_one] at hb
  obtain hs | hs := Int.natAbs_eq d
  · exact ⟨u, v, by grind⟩
  · exact ⟨u, -v, by grind⟩

lemma reg_prime_prod {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (h : (p : ℤ) ∣ x * y) : (p : ℤ) ∣ x ∨ (p : ℤ) ∣ y := by
  simpa only [Int.natCast_dvd, Int.natAbs_mul, hp.dvd_mul] using h

theorem OMA.solution : type_of% @OMA.S_mo_282457.main := by
  intro a b c r p hp _ h hd
  have ha : ¬ (p : ℤ) ∣ 2 * a := by
    rintro ⟨w, hw⟩
    exact h ⟨3 * w, by grind⟩
  have ht : ¬ (p : ℤ) ∣ 2 := by
    rintro ⟨w, hw⟩
    apply ha
    exact ⟨w * a, by grind⟩
  obtain ⟨u, v, hb⟩ := reg_bez_prime p hp (2 * a) ha
  let n := -(b + a * r) * v
  have hx : 2 * a * n + b + a * r = (p : ℤ) * (u * (b + a * r)) := by
    dsimp [n]
    have he := congrArg (fun z : ℤ => z * (b + a * r)) hb
    grind
  obtain ⟨k, hk⟩ := hd
  have finish (y : ℤ) (s : ℤ) (hs : s ^ 2 = a ^ 2 * r ^ 2)
      (he : 2 * a * y + b + s = (p : ℤ) * (u * (b + a * r))) :
      (p : ℤ) ∣ a * y ^ 2 + b * y + c := by
    have hh : (p : ℤ) ∣ 2 * ((2 * a) * (a * y ^ 2 + b * y + c)) := by
      refine ⟨k + (2 * a * y + b - s) * (u * (b + a * r)), ?_⟩
      calc
        _ = (a ^ 2 * r ^ 2 - (b ^ 2 - 4 * a * c)) +
            (2 * a * y + b - s) * (2 * a * y + b + s) := by grind
        _ = _ := by rw [he, hk]; grind
    exact (reg_prime_prod hp ((reg_prime_prod hp hh).resolve_left ht)).resolve_left ha
  exact ⟨n, finish n (a * r) (by grind) hx,
    finish (n + r) (-(a * r)) (by grind) (by grind)⟩
