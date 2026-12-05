import OMAStatements.S_mo_141090

open OMA.S_mo_141090

theorem OMA.solution : type_of% @OMA.S_mo_141090.main := by
  constructor
  · intro n m hn hnon hmono
    have hiff : ∀ s : ℤ, branches n m s ↔
        m 1 ≤ s ∧ s ≤ m 0 ∧ ∀ i, 2 ≤ i → i < n → m i = 0 := by
      intro s
      constructor
      · rintro ⟨h, _⟩
        have hfirst : s ≤ m 0 ∧ m 1 ≤ s := by
          simpa using h 0 (by omega)
        refine ⟨hfirst.2, hfirst.1, ?_⟩
        intro i hi hin
        cases i with
        | zero => omega
        | succ j =>
          have hj : j ≠ 0 := by omega
          have hle : m (j + 1) ≤ 0 := by
            simpa [hj] using (h j hin).2
          exact le_antisymm hle (hnon _ hin)
      · rintro ⟨hlo, hhi, htail⟩
        constructor
        · intro i hi
          by_cases he : i = 0
          · subst i
            simpa using And.intro hhi hlo
          · have ht := htail (i + 1) (by omega) hi
            have hpos := hnon i (by omega)
            simp [he, ht, hpos]
        · have hlast : n - 1 ≠ 0 := by omega
          simpa [hlast] using hnon (n - 1) (by omega)
    refine ⟨hiff, ?_⟩
    intro s hs
    obtain ⟨hlo, hhi, hz⟩ := (hiff s).mp hs
    have hle := le_trans hlo hhi
    constructor
    · constructor
      · intro h
        exact le_antisymm hlo (h _ ((hiff _).mpr ⟨le_rfl, hle, hz⟩))
      · intro he t ht
        exact he.ge.trans ((hiff t).mp ht).1
    · constructor
      · intro h
        exact le_antisymm (h _ ((hiff _).mpr ⟨hle, le_rfl, hz⟩)) hhi
      · intro he t ht
        exact ((hiff t).mp ht).2.1.trans he.le
  · intro m s
    constructor
    · intro h
      have hab : |s| ≤ m 0 := by simpa using h.2
      exact abs_le.mp hab
    · intro h
      constructor
      · intro i hi
        omega
      · simpa using (abs_le.mpr h)
