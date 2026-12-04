import OMAStatements.S_mo_430534

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_430534.main := by
  refine ⟨1, 1, by simp, by simp, fun f => ?_⟩
  by_cases h : f 1 1 = 8
  · refine ⟨-1, 1, 1, -1, ⟨by simp, by simp, ?_, by simp, by simp⟩, ?_⟩
    · intro i j hij
      have : i ≠ j := ne_of_gt hij
      simp [Matrix.one_apply, this]
    · rw [h]
      simp [OMA.S_mo_430534.objective, Fin.sum_univ_two, Matrix.one_apply]
  · refine ⟨1, 1, 1, 1, ⟨by simp, by simp, ?_, by simp, by simp⟩, ?_⟩
    · intro i j hij
      have : i ≠ j := ne_of_gt hij
      simp [Matrix.one_apply, this]
    · intro h'
      apply h
      rw [← h']
      simp [OMA.S_mo_430534.objective, Fin.sum_univ_two, Matrix.one_apply]
      norm_num
