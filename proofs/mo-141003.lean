import OMAStatements.S_mo_141003

open ArithmeticFunction UniqueFactorizationMonoid

theorem OMA.solution : type_of% @OMA.S_mo_141003.main := by
  intro d hd
  let f : ArithmeticFunction ℚ := ⟨fun n => 1 / (n : ℚ) ^ 2, by simp⟩
  have hf : f.IsMultiplicative := by
    constructor
    · change 1 / ((1 : ℕ) : ℚ) ^ 2 = 1
      norm_num
    · intro m n _
      change 1 / ((m * n : ℕ) : ℚ) ^ 2 = (1 / (m : ℚ) ^ 2) * (1 / (n : ℚ) ^ 2)
      simp [mul_pow, one_div, mul_comm]
  have he := IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree f hf
    (n := radical d) squarefree_radical
  rw [Nat.primeFactors_radical] at he
  have hsub : (radical d).divisors ⊆ d.divisors := by
    intro r hr
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hr).1.trans radical_dvd_self, hd.ne'⟩
  calc
    _ = ∑ r ∈ (radical d).divisors, (ArithmeticFunction.moebius r : ℚ) / (r : ℚ) ^ 2 := by
      symm
      apply Finset.sum_subset hsub
      intro r hr hnot
      have hns : ¬ Squarefree r := by
        intro hs
        apply hnot
        exact Nat.mem_divisors.mpr ⟨hs.isRadical d (radical d)
          ((Nat.mem_divisors.mp hr).1.trans (Nat.dvd_radical_pow_self hd.ne')), radical_ne_zero⟩
      simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]
    _ = _ := by
      simpa [f, div_eq_mul_inv] using he.symm
