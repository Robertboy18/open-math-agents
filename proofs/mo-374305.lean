import OMAStatements.S_mo_374305

theorem OMA.solution : type_of% @OMA.S_mo_374305.main := by
  intro k hk₁ hk₈
  interval_cases k <;> norm_num [Nat.factorial]
