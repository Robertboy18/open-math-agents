import OMAStatements.S_arxiv_2605_06845

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_06845.main := by
  intro x y M hx hy hM hbound hexp
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rw [Real.log_exp] at hlog
  have hden : 1 ≤ M * Real.log x := by
    simpa only [mul_comm] using (div_le_iff₀ hM).mp hlog
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hden)).mpr
  by_cases h : y ≤ x
  · calc
      x ≤ M * y * Real.log y := hbound
      _ ≤ M * y * Real.log x :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hy h) (mul_pos hM hy).le
      _ = y * (M * Real.log x) := by ring
  · calc
      x ≤ y := (lt_of_not_ge h).le
      _ = y * 1 := by ring
      _ ≤ y * (M * Real.log x) := mul_le_mul_of_nonneg_left hden hy.le
