import OMAStatements.S_mo_401877

theorem OMA.solution : type_of% @OMA.S_mo_401877.main := by
  intro X R a h0 hR
  refine ⟨fun ha => ⟨fun ⟨K, hK⟩ => ?_, fun ⟨C, hC⟩ => ?_⟩, fun ha => ⟨fun h => ?_, fun ⟨x, hx⟩ => ?_⟩⟩
  · refine ⟨K * (1 - 2 * a), fun x => ?_⟩
    have h1 := hK x 1 zero_le_one
    rw [hR x 1 zero_le_one] at h1
    have hpos : (0:ℝ) < 1 - 2 * a * 1 := by linarith
    rw [one_mul, div_le_iff₀ hpos] at h1
    simpa using h1
  · refine ⟨C / (-2 * a), fun x t ht => ?_⟩
    rw [hR x t ht]
    have hpos : (0:ℝ) < 1 - 2 * a * t := by nlinarith
    have hna : (0:ℝ) < -2 * a := by linarith
    rw [← mul_div_assoc, div_le_div_iff₀ hpos hna]
    have hx0 := h0 x
    have hCx := hC x
    nlinarith [mul_nonneg ht hx0, mul_nonneg ht (sub_nonneg.2 hCx)]
  · subst ha
    obtain ⟨x, t, ht, hlt⟩ := h 0
    refine ⟨x, ?_⟩
    rw [hR x t ht] at hlt
    simp at hlt
    rcases (h0 x).lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at hlt; simp at hlt
  · subst ha
    intro K
    refine ⟨x, (|K| + 1) / R x 0, by positivity, ?_⟩
    rw [hR x ((|K| + 1) / R x 0) (by positivity)]
    simp only [mul_zero, zero_mul, sub_zero, div_one]
    rw [div_mul_cancel₀ _ hx.ne']
    linarith [le_abs_self K]
