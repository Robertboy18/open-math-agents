import OMAStatements.S_arxiv_1801_01878

open PowerSeries

lemma I_zpow_emod (m : ℤ) : Complex.I ^ m = Complex.I ^ (m % 4) := by
  have h4 : Complex.I ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast, Complex.I_pow_four]
  have e : Complex.I ^ m = Complex.I ^ (4 * (m / 4) + m % 4) := by
    congr 1; omega
  rw [e, zpow_add₀ Complex.I_ne_zero, zpow_mul, h4, one_zpow, one_mul]

lemma key_sum (m : ℤ) :
    (∑ k ∈ Finset.range 4, (Complex.I ^ m) ^ k / 4) = if m % 4 = 0 then 1 else 0 := by
  rw [I_zpow_emod m]
  have h : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;>
    simp [Finset.sum_range_succ, pow_succ, Complex.ext_iff] <;> norm_num

lemma term_eq (α : ℤ) (n k : ℕ) :
    Complex.I ^ (-α * (k : ℤ)) / 4 * (Complex.I ^ k) ^ n =
      (Complex.I ^ ((n : ℤ) - α)) ^ k / 4 := by
  rw [← zpow_natCast (Complex.I ^ ((n : ℤ) - α)) k, ← zpow_mul, ← pow_mul,
    ← zpow_natCast Complex.I (k * n)]
  rw [div_mul_eq_mul_div, ← zpow_add₀ Complex.I_ne_zero]
  congr 2
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_01878.main := by
  intro R _ _ ψ α
  ext n
  simp only [map_sum, coeff_C_mul, coeff_rescale, coeff_mk]
  have : ∀ k ∈ Finset.range 4,
      algebraMap ℂ R (Complex.I ^ (-α * (k : ℤ)) / 4) *
        ((algebraMap ℂ R (Complex.I ^ k)) ^ n * coeff n ψ) =
      algebraMap ℂ R ((Complex.I ^ ((n : ℤ) - α)) ^ k / 4) * coeff n ψ := by
    intro k _
    rw [← term_eq]
    simp only [map_mul, map_pow]
    ring
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← map_sum, key_sum]
  have hiff : ((n : ℤ) ≡ α [ZMOD 4]) ↔ ((n : ℤ) - α) % 4 = 0 := by
    unfold Int.ModEq; omega
  by_cases h : ((n : ℤ) - α) % 4 = 0
  · rw [if_pos h, if_pos (hiff.mpr h)]; simp
  · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]; simp
