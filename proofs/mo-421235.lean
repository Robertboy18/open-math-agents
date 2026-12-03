import OMAStatements.S_mo_421235

open OMA.S_mo_421235

theorem OMA.solution : type_of% @OMA.S_mo_421235.main := by
  constructor
  · rw [Fin.sum_univ_four]
    change (1 + (-1) + 0 + 0 : ℝ) / 4 = 0
    norm_num
  constructor
  · rw [Fin.sum_univ_four]
    change ((1 : ℝ)^2 + (-1)^2 + 0^2 + 0^2) / 4 = 1/2
    norm_num
  · intro n w
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    rw [mul_div_cancel_left₀ _ hn]
    unfold sample
    split_ifs <;> norm_num
