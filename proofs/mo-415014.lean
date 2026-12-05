import OMAStatements.S_mo_415014

lemma mo415014_prop (a b u v : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) (huv : u ≠ 0 ∨ v ≠ 0)
    (h : a * v - b * u = 0) : ∃ c : ℂ, c ≠ 0 ∧ u = c * a ∧ v = c * b := by
  rcases hab with ha | hb
  · refine ⟨u / a, ?_, ?_, ?_⟩
    · intro hc
      have hu : u = 0 := by
        rcases div_eq_zero_iff.mp hc with h1 | h1
        · exact h1
        · exact absurd h1 ha
      have hv : v = 0 := by
        subst hu
        have : a * v = 0 := by linear_combination h
        rcases mul_eq_zero.mp this with h1 | h1
        · exact absurd h1 ha
        · exact h1
      rcases huv with h1 | h1 <;> contradiction
    · field_simp
    · field_simp
      linear_combination h
  · refine ⟨v / b, ?_, ?_, ?_⟩
    · intro hc
      have hv : v = 0 := by
        rcases div_eq_zero_iff.mp hc with h1 | h1
        · exact h1
        · exact absurd h1 hb
      have hu : u = 0 := by
        subst hv
        have : b * u = 0 := by linear_combination -h
        rcases mul_eq_zero.mp this with h1 | h1
        · exact absurd h1 hb
        · exact h1
      rcases huv with h1 | h1 <;> contradiction
    · field_simp
      linear_combination -h
    · field_simp

theorem OMA.solution : type_of% @OMA.S_mo_415014.main := by
  refine ⟨fun a b u v => a * v - b * u, Polynomial.X, Polynomial.X, fun _ _ _ _ => rfl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b t
    simp only [Polynomial.eval_X]
    constructor <;> intro hh <;> linear_combination -hh
  · intro a b s
    simp only [Polynomial.eval_X]
    constructor <;> intro hh <;> linear_combination hh
  · intro a b
    ring
  · intro a b u v hab huv hh
    exact mo415014_prop a b u v hab huv hh
  · intro R x t p hp
    have hp' : p = Polynomial.X := by
      rcases hp with hp | hp
      · exact hp
      · exact hp
    subst hp'
    apply le_antisymm
    · rw [Ideal.span_le]
      intro y hy
      rcases hy with hy | hy
      · subst hy
        exact Ideal.subset_span rfl
      · have hy' : y = x * Polynomial.aeval t (Polynomial.X : Polynomial ℂ) := hy
        subst hy'
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · apply Ideal.span_mono
      intro y hy
      exact Or.inl hy
  · intro u v
    simp
