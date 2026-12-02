import OMAStatements.S_mo_235845

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_235845.main := by
  intro α center radius _ hdist hiso r
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply (IntermediateField.adjoin ℚ ({α} : Set ℂ)).add_mem
    · exact IntermediateField.mem_adjoin_simple_self ℚ α
    · exact (IntermediateField.adjoin ℚ ({α} : Set ℂ)).algebraMap_mem r
  · exact (minpoly.add_algebraMap α r).symm
  · rw [natDegree_comp, natDegree_X_sub_C, mul_one]
  · simpa only [Complex.dist_eq, add_sub_add_right_eq_sub] using hdist
  · intro z hz hroot
    apply sub_eq_iff_eq_add.mp
    apply hiso (z - (r : ℂ))
    · have he : z - (r : ℂ) - center = z - (center + (r : ℂ)) := by abel
      simpa only [Complex.dist_eq, he] using hz
    · simp only [aeval_comp, map_sub, aeval_X, aeval_C] at hroot
      exact hroot
