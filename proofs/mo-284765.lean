import OMAStatements.S_mo_284765

theorem OMA.solution : type_of% @OMA.S_mo_284765.main := by
  intro a b R n ha hb
  calc
    ‖a ^ n + b ^ n‖ ≤ ‖a‖ ^ n + ‖b‖ ^ n := by
      simpa only [norm_pow] using (norm_add_le (a ^ n) (b ^ n))
    _ ≤ R ^ n + R ^ n :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg a) ha n)
        (pow_le_pow_left₀ (norm_nonneg b) hb n)
    _ = 2 * R ^ n := (two_mul _).symm
