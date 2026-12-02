import OMAStatements.S_mo_84152
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

lemma inv84152 {q : ℕ} (hq : q.Prime) (z : ZMod q) (hz : z ≠ 0) :
    z * z⁻¹ = 1 := by
  letI : NeZero q := ⟨hq.ne_zero⟩
  have hd : ¬ q ∣ z.val := by
    intro hd
    apply hz
    rw [← ZMod.natCast_zmod_val z]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [ZMod.mul_inv_eq_gcd, (hq.coprime_iff_not_dvd.mpr hd).symm.gcd_eq_one, Nat.cast_one]

lemma zero84152 {q : ℕ} (hq : q.Prime) (z : ZMod q) (hz : z ^ 2 = 0) : z = 0 := by
  by_contra h
  have hi := inv84152 hq z h
  have he : z ^ 2 * z⁻¹ = z := by rw [sq, mul_assoc, hi, mul_one]
  apply h
  simpa [hz] using he.symm

lemma descent84152 (q : ℕ) (a : ℤ) (hq : q.Prime)
    (ha : ¬ ∃ t : ZMod q, t ^ 2 = (a : ZMod q)) (n : ℕ) :
    ∀ u v w : ℤ, w.natAbs = n → w ≠ 0 →
      v ^ 2 = (q : ℤ) * u ^ 2 + a * w ^ 2 → False := by
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v w hn hw h
    have hm := congrArg (fun b : ℤ => (b : ZMod q)) h
    have hm' : (v : ZMod q) ^ 2 = (a : ZMod q) * (w : ZMod q) ^ 2 := by
      simpa using hm
    by_cases hwz : (w : ZMod q) = 0
    · have hvz : (v : ZMod q) = 0 := by
        apply zero84152 hq
        simpa [hwz] using hm'
      obtain ⟨w', rfl⟩ := (CharP.intCast_eq_zero_iff (ZMod q) q w).mp hwz
      obtain ⟨v', rfl⟩ := (CharP.intCast_eq_zero_iff (ZMod q) q v).mp hvz
      have hu : u ^ 2 = (q : ℤ) * (v' ^ 2 - a * w' ^ 2) := by
        apply mul_left_cancel₀ hq0
        grind only
      have hum := congrArg (fun b : ℤ => (b : ZMod q)) hu
      have huz : (u : ZMod q) = 0 := by
        apply zero84152 hq
        simpa using hum
      obtain ⟨u', rfl⟩ := (CharP.intCast_eq_zero_iff (ZMod q) q u).mp huz
      have hw' : w' ≠ 0 := by
        intro e
        simp [e] at hw
      have hlt : w'.natAbs < n := by
        rw [← hn, Int.natAbs_mul, Int.natAbs_natCast]
        exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hw') hq.one_lt
      apply ih w'.natAbs hlt u' v' w' rfl hw'
      apply mul_left_cancel₀ (pow_ne_zero 2 hq0)
      grind only
    · apply ha
      refine ⟨(v : ZMod q) * (w : ZMod q)⁻¹, ?_⟩
      rw [mul_pow, hm', mul_assoc, ← mul_pow, inv84152 hq _ hwz, one_pow, mul_one]

lemma den84152 (z : ℚ) : z * (z.den : ℚ) = (z.num : ℚ) := by
  have he := Rat.num_divInt_den z
  rw [Rat.divInt_eq_div] at he
  have hc : ((z.den : ℤ) : ℚ) = (z.den : ℚ) := by first | rfl | grind
  have he' : (z.num : ℚ) / (z.den : ℚ) = z := by rw [← hc]; exact he
  have hn : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.pos.ne'
  first | exact ((div_eq_iff hn).mp he').symm | grind

theorem OMA.solution : type_of% @OMA.S_mo_84152.main := by
  intro q a hq ha
  have h₂ : ¬ ∃ x y : ℚ, y ^ 2 = q * x ^ 2 + a := by
    rintro ⟨x, y, h⟩
    apply descent84152 q a hq ha _ (x.num * (y.den : ℤ))
      (y.num * (x.den : ℤ)) ((x.den : ℤ) * (y.den : ℤ)) rfl
    · exact mul_ne_zero (by exact_mod_cast x.pos.ne') (by exact_mod_cast y.pos.ne')
    · have he : ((y.num : ℚ) * x.den) ^ 2 =
          q * ((x.num : ℚ) * y.den) ^ 2 + a * ((x.den : ℚ) * y.den) ^ 2 := by
        rw [← den84152 y, ← den84152 x]
        grind only
      exact_mod_cast he
  refine ⟨h₂, ?_⟩
  rintro ⟨x, y, h⟩
  apply h₂
  refine ⟨x ^ 2, y, ?_⟩
  grind only
