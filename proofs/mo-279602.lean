import OMAStatements.S_mo_279602

open OMA.S_mo_279602

theorem OMA.solution : type_of% @OMA.S_mo_279602.main := by
  intro N
  constructor
  · intro z hz
    calc
      ‖S N z‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖z ^ (H n : ℂ)‖ :=
        norm_sum_le _ _
      _ = (N : ℝ) := by simp [Complex.norm_cpow_real, hz, Nat.card_Icc]
  · simp [S, Complex.one_cpow, Nat.card_Icc, Complex.norm_natCast]
