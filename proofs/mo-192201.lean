import OMAStatements.S_mo_192201

open OMA.S_mo_192201
open Polynomial Finset
open scoped fwdDiff

lemma oma_eval_binom (m n : ℕ) : (binomPoly n).eval (m : ℚ) = m.choose n := by
  simp only [binomPoly, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  rw [← descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have h : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma oma_coeff_diff (f : Polynomial ℚ) (n : ℕ) :
    newtonCoeff f n = (Δ_[(1 : ℚ)])^[n] f.eval 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  simp [newtonCoeff, zsmul_eq_mul]

lemma oma_coeff_high (f : Polynomial ℚ) (n : ℕ) (h : f.natDegree < n) :
    newtonCoeff f n = 0 := by
  rw [oma_coeff_diff, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt h]
  rfl

lemma oma_expansion (f : Polynomial ℚ) (k : ℕ) :
    f.eval (k : ℚ) = ∑ n ∈ range (f.natDegree + 1), (k.choose n : ℚ) * newtonCoeff f n := by
  calc
    _ = ∑ n ∈ range (k + 1), (k.choose n : ℚ) * newtonCoeff f n := by
      simpa [oma_coeff_diff, nsmul_eq_mul] using shift_eq_sum_fwdDiff_iter (1 : ℚ) f.eval k 0
    _ = _ := by
      rcases le_total k f.natDegree with h | h
      · apply sum_subset (range_mono (Nat.succ_le_succ h))
        intro n hn hn'
        simp only [mem_range] at hn'
        simp [Nat.choose_eq_zero_of_lt (show k < n by omega)]
      · symm
        apply sum_subset (range_mono (Nat.succ_le_succ h))
        intro n hn hn'
        simp only [mem_range] at hn'
        simp [oma_coeff_high f n (by omega)]

lemma oma_sum_choose (m n : ℕ) : (∑ k ∈ range m, k.choose n) = m.choose (n + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

lemma oma_weight (m n : ℕ) (c : ℚ) :
    c / ((n + 1 : ℕ) : ℚ) * (m.choose n : ℚ) =
      1 / ((m + 1 : ℕ) : ℚ) * (((m + 1).choose (n + 1) : ℚ) * c) := by
  have h : ((m + 1 : ℕ) : ℚ) * (m.choose n : ℚ) =
      ((m + 1).choose (n + 1) : ℚ) * ((n + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq m n
  have hm : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination c * h

theorem OMA.solution : type_of% @OMA.S_mo_192201.main := by
  intro f m
  simp only [newtonDivide, eval_finsetSum, eval_mul, eval_C, oma_eval_binom]
  simp_rw [oma_expansion f]
  rw [sum_comm (s := range (m + 1)) (t := range (f.natDegree + 1)), mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [← sum_mul, ← Nat.cast_sum, oma_sum_choose]
  exact oma_weight m n _
