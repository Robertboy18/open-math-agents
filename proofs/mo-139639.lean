import OMAStatements.S_mo_139639

theorem OMA.solution : type_of% @OMA.S_mo_139639.main := by
  intro a c b₁ b₂ b₃ b₄ hac l u
  constructor
  · rintro ⟨x, y, h1, h2, h3, h4⟩
    have hmm : min l u < (x : ℝ) ∧ (x : ℝ) < max l u := by
      rcases lt_or_gt_of_ne hac with h | h
      · have hneg : a - c < 0 := by linarith
        have hu : u < (x : ℝ) := by
          show (b₃ - b₂) / (a - c) < (x : ℝ)
          rw [div_lt_iff_of_neg hneg]; nlinarith
        have hl : (x : ℝ) < l := by
          show (x : ℝ) < (b₄ - b₁) / (a - c)
          rw [lt_div_iff_of_neg hneg]; nlinarith
        exact ⟨lt_of_le_of_lt (min_le_right _ _) hu, lt_of_lt_of_le hl (le_max_left _ _)⟩
      · have hpos : 0 < a - c := by linarith
        have hu : (x : ℝ) < u := by
          show (x : ℝ) < (b₃ - b₂) / (a - c)
          rw [lt_div_iff₀ hpos]; nlinarith
        have hl : l < (x : ℝ) := by
          show (b₄ - b₁) / (a - c) < (x : ℝ)
          rw [div_lt_iff₀ hpos]; nlinarith
        exact ⟨lt_of_le_of_lt (min_le_left _ _) hl, lt_of_lt_of_le hu (le_max_right _ _)⟩
    refine ⟨x, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      have e1 := Int.floor_lt.mpr hmm.1
      have e2 := Int.lt_ceil.mpr hmm.2
      omega
    · have e : ⌊max (a * x + b₂) (c * x + b₄)⌋ < y := Int.floor_lt.mpr (max_lt h2 h4)
      have e' : ((⌊max (a * x + b₂) (c * x + b₄)⌋ + 1 : ℤ) : ℝ) ≤ (y : ℝ) := by
        exact_mod_cast e
      exact lt_of_le_of_lt e' (lt_min h1 h3)
  · rintro ⟨x, -, h⟩
    have hf := Int.lt_floor_add_one (max (a * x + b₂) (c * x + b₄))
    refine ⟨x, ⌊max (a * x + b₂) (c * x + b₄)⌋ + 1, ?_, ?_, ?_, ?_⟩
    · exact (lt_min_iff.mp h).1
    · push_cast; exact lt_of_le_of_lt (le_max_left _ _) hf
    · exact (lt_min_iff.mp h).2
    · push_cast; exact lt_of_le_of_lt (le_max_right _ _) hf
