import OMAStatements.S_mo_352099

theorem OMA.solution : type_of% @OMA.S_mo_352099.main := by
  intro n
  refine ⟨fun i => by positivity, ?_, fun i j => by simp⟩
  intro i j h
  have h1 : (((i.val : ℝ) + 1, (0 : ℝ)) : ℝ × ℝ) ∈
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = ((i.val : ℝ) + 1) ^ 2} := by
    simp
  have h2 : (((i.val : ℝ) + 1, (0 : ℝ)) : ℝ × ℝ) ∈
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = ((j.val : ℝ) + 1) ^ 2} := by
    have h' : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = ((i.val : ℝ) + 1) ^ 2} =
        {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = ((j.val : ℝ) + 1) ^ 2} := h
    rw [← h']
    exact h1
  have h3 : ((i.val : ℝ) + 1) ^ 2 + (0 : ℝ) ^ 2 = ((j.val : ℝ) + 1) ^ 2 := h2
  have hi : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hj : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
  have h4 : (i.val : ℝ) = (j.val : ℝ) := by nlinarith
  exact Fin.ext (Nat.cast_injective h4)
