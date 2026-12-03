import OMAStatements.S_mo_239351

theorem OMA.solution : type_of% @OMA.S_mo_239351.main := by
  intro q h0 h1
  have he : (fun n : ℕ => q ^ (n + 1)) = fun n => q ^ n * q := by
    ext n; rw [pow_succ]
  have hg : Summable (fun n : ℕ => q ^ (n + 1)) := by
    rw [he]; exact (summable_geometric_of_lt_one h0 h1).mul_right q
  have hle : ∀ n : ℕ, q ^ ((n + 1) ^ 2) ≤ q ^ (n + 1) := fun n =>
    pow_le_pow_of_le_one h0 h1.le (by nlinarith)
  have hs : Summable (fun n : ℕ => q ^ ((n + 1) ^ 2)) :=
    Summable.of_nonneg_of_le (fun n => pow_nonneg h0 _) hle hg
  refine ⟨hs, (Summable.tsum_le_tsum hle hs hg).trans (le_of_eq ?_)⟩
  rw [he, tsum_mul_right, tsum_geometric_of_lt_one h0 h1, div_eq_mul_inv, mul_comm]
