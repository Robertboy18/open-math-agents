import OMAStatements.S_mo_434831

theorem OMA.mo434831_sign_mul (x : ℝ) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ε * x = |x| := by
  rcases le_or_gt 0 x with h | h
  · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h]; ring⟩
  · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩

theorem OMA.solution : type_of% @OMA.S_mo_434831.main := by
  intro v hv
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max (fun i => |v i|)
    obtain ⟨ε, hε, he⟩ := OMA.mo434831_sign_mul (v i)
    refine ⟨i, ε, hε, ?_, ?_, ?_⟩
    · rw [he]; exact abs_nonneg _
    · rw [he]; exact hv i
    · intro j; rw [he]; exact hi j
  · intro i j hi hj
    by_contra h
    have h1 := hi j (Ne.symm h)
    have h2 := hj i h
    linarith
