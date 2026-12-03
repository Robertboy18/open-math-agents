import OMAStatements.S_mo_233902

theorem OMA.solution : type_of% @OMA.S_mo_233902.main := by
  intro x y w v t hxy hw hv
  refine ⟨?_, ?_, ?_⟩
  · rcases le_total w v with h | h
    · rw [min_eq_left h]
      rcases abs_cases (t-x) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (t-y) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rw [h1, h2] <;> nlinarith
    · rw [min_eq_right h]
      rcases abs_cases (t-x) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (t-y) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rw [h1, h2] <;> nlinarith
  · intro h
    rw [min_eq_right h, sub_self, abs_zero, abs_of_nonpos (by linarith)]
    ring
  · intro h
    rw [min_eq_left h, sub_self, abs_zero, abs_of_nonneg (by linarith)]
    ring
