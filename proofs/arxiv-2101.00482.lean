import OMAStatements.S_arxiv_2101_00482

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_00482.main := by
  intro k ι _ _ w e F hF
  have h1 : (∑ i : ι, w i • (X i * pderiv i F)) = e • F := hF.sum_weight_X_mul_pderiv
  refine ⟨h1, fun he => ?_⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    intro p hp
    rcases hp with rfl | hp
    · have hmem : e • p ∈ Ideal.span (Set.range fun i ↦ pderiv i p) := by
        rw [← h1]
        refine Ideal.sum_mem _ fun i _ => ?_
        refine Submodule.smul_of_tower_mem _ _ ?_
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      have : p = C ((e : k)⁻¹) * (e • p) := by
        rw [nsmul_eq_mul, ← mul_assoc, ← map_natCast C, ← C_mul, inv_mul_cancel₀ he, C_1, one_mul]
      have h2 := Ideal.mul_mem_left _ (C ((e : k)⁻¹)) hmem
      rw [← this] at h2
      exact h2
    · exact Ideal.subset_span hp
  · exact Ideal.span_mono (Set.subset_insert _ _)
