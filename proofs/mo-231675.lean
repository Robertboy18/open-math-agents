import OMAStatements.S_mo_231675

theorem OMA.solution : type_of% @OMA.S_mo_231675.main := by
  intro d t hd
  constructor
  · intro x
    rw [div_le_iff₀ (show (0 : ℝ) < d by exact_mod_cast hd), mul_comm d t]
    exact_mod_cast (Iff.rfl : x ≤ t * d ↔ x ≤ t * d)
  · simp [Nat.card_Icc]
