import OMAStatements.S_mo_217990

theorem OMA.solution : type_of% @OMA.S_mo_217990.main := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · unfold OMA.S_mo_217990.fluxThreeHalves OMA.S_mo_217990.flux3
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx, if_pos (mul_self_nonneg x), Real.sqrt_mul_self hx]
    · rw [abs_of_neg hx, if_neg (by nlinarith)]
      have h : -(x * -x) = (-x) * (-x) := by ring
      rw [h, Real.sqrt_mul_self (by linarith)]
      ring
  · unfold OMA.S_mo_217990.fluxThreeHalves OMA.S_mo_217990.flux3
    split_ifs with hy
    · rw [abs_of_nonneg (Real.sqrt_nonneg y), Real.mul_self_sqrt hy]
    · rw [not_le] at hy
      rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
      have := Real.mul_self_sqrt (show (0:ℝ) ≤ -y by linarith)
      linarith
