import OMAStatements.S_mo_134131

theorem OMA.solution : type_of% @OMA.S_mo_134131.main := by
  intro x y hc hx
  have h : 1 + x ≠ 0 := by
    intro hz
    apply hx
    linarith
  let t := y / (1 + x)
  have ht : t * (1 + x) = y := div_mul_cancel₀ y h
  have hs : t ^ 2 * (1 + x) = 1 - x := by
    apply mul_right_cancel₀ h
    calc
      t ^ 2 * (1 + x) * (1 + x) = (t * (1 + x)) ^ 2 := by ring
      _ = (1 - x) * (1 + x) := by rw [ht]; nlinarith [hc]
  have hd : 1 + t ^ 2 ≠ 0 := by positivity
  refine ⟨t, (eq_div_iff hd).2 ?_, (eq_div_iff hd).2 ?_⟩
  · linear_combination hs
  · rw [← ht]
    linear_combination t * hs
