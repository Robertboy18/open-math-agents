import OMAStatements.S_mo_102644

open OMA.S_mo_102644

lemma mo102644_exists (x : ℝ) :
    ∃ y : ℝ, (0 ≤ y ∧ y ≤ 1) ∧ orbit x y := by
  let k : ℤ := ⌊(x + 1) / 2⌋
  have h₁ : (k : ℝ) ≤ (x + 1) / 2 := Int.floor_le _
  have h₂ : (x + 1) / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  by_cases h : 0 ≤ x - 2 * (k : ℝ)
  · refine ⟨x - 2 * (k : ℝ), ⟨h, by linarith⟩, k, Or.inl ?_⟩
    ring
  · refine ⟨2 * (k : ℝ) - x, ⟨by linarith, by linarith⟩, k, Or.inr ?_⟩
    ring

lemma mo102644_diff {y z : ℝ} (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1)
    (d : ℤ) (h : y - z = 2 * (d : ℝ)) : y = z := by
  obtain ⟨hy₀, hy₁⟩ := hy
  obtain ⟨hz₀, hz₁⟩ := hz
  have hl : (-1 : ℝ) < (d : ℝ) := by linarith
  have hu : (d : ℝ) < 1 := by linarith
  have hl' : (-1 : ℤ) < d := by exact_mod_cast hl
  have hu' : d < 1 := by exact_mod_cast hu
  have hd : d = 0 := by omega
  rw [hd] at h
  norm_num at h
  linarith

lemma mo102644_sum {y z : ℝ} (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1)
    (d : ℤ) (h : y + z = 2 * (d : ℝ)) : y = z := by
  obtain ⟨hy₀, hy₁⟩ := hy
  obtain ⟨hz₀, hz₁⟩ := hz
  have hl : (0 : ℝ) ≤ (d : ℝ) := by linarith
  have hu : (d : ℝ) ≤ 1 := by linarith
  have hl' : 0 ≤ d := by exact_mod_cast hl
  have hu' : d ≤ 1 := by exact_mod_cast hu
  have hd : d = 0 ∨ d = 1 := by omega
  rcases hd with rfl | rfl <;> norm_num at h <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_102644.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    simp [reflectZero]
  · intro x
    change 2 - (2 - x) = x
    ring
  · intro x
    change 2 - (-x) = x + 2
    ring
  · intro x
    obtain ⟨z, hz, hzo⟩ := mo102644_exists x
    refine ⟨z, ⟨hz, hzo⟩, ?_⟩
    rintro y ⟨hy, hyo⟩
    obtain ⟨k, hk⟩ := hyo
    obtain ⟨l, hl⟩ := hzo
    rcases hk with hk | hk <;> rcases hl with hl | hl
    · apply mo102644_diff hy hz (l - k)
      push_cast
      linarith
    · apply mo102644_sum hy hz (l - k)
      push_cast
      linarith
    · apply mo102644_sum hy hz (k - l)
      push_cast
      linarith
    · apply mo102644_diff hy hz (k - l)
      push_cast
      linarith
