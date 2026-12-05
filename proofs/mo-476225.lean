import OMAStatements.S_mo_476225

open OMA.S_mo_476225

theorem OMA.solution : type_of% @OMA.S_mo_476225.main := by
  intro z hz
  have hi : Function.Injective (fun n : ℕ => (2 : ℕ) ^ n) :=
    Nat.pow_right_injective (by decide)
  have hs : Summable (fun n : ℕ => z ^ ((2 : ℕ) ^ n)) :=
    (summable_geometric_of_norm_lt_one hz).comp_injective hi
  have shift (n : ℕ) : z ^ ((2 : ℕ) ^ (n + 1)) = (z ^ 2) ^ ((2 : ℕ) ^ n) := by
    rw [pow_succ' (2 : ℕ) n, pow_mul]
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm]
  symm
  simpa only [f, pow_zero, pow_one, shift] using hs.tsum_eq_zero_add
