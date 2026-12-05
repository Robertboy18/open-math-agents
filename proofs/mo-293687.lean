import OMAStatements.S_mo_293687

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open OMA.S_mo_293687

theorem OMA.solution : type_of% @OMA.S_mo_293687.main := by
  intro X Y _ _ _ _ _ _ R A hRA
  let C : ℝ≥0 := ‖A‖₊ + 1
  have hC : ‖A‖₊ ≤ C := le_add_of_nonneg_right zero_le_one
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro T r s _ _ _
  let E : (Fin (r + 1) → ℝ → X) →ₗ[ℝ] (Fin (r + 1) → ℝ → Y) :=
    { toFun := fun u j t => A (u j t)
      map_add' := by
        intro u v
        funext j t
        exact A.map_add _ _
      map_smul' := by
        intro c u
        funext j t
        exact A.map_smul c _ }
  have hE (u : Fin (r + 1) → ℝ → X) (j) (t) : E u j t = A (u j t) := rfl
  refine ⟨E, hE, ?_⟩
  intro u hu
  obtain ⟨hLp, htest⟩ := hu
  refine ⟨⟨fun j => A.comp_memLp' (hLp j), ?_⟩, ?_, ?_⟩
  · intro j φ hφ hc hs
    obtain ⟨hf, hg, he⟩ := htest j φ hφ hc hs
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hE, map_smul] using A.integrable_comp hf
    · simpa only [hE, map_smul] using A.integrable_comp hg
    · have h := congrArg (fun x => A x) he
      rw [map_neg, ← A.integral_comp_comm hf, ← A.integral_comp_comm hg] at h
      simpa only [hE, map_smul] using h
  · exact Eventually.of_forall fun t j => hRA (u j t)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    apply eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := C)
    exact Eventually.of_forall fun t =>
      (A.le_opNNNorm (u j t)).trans (mul_le_mul_of_nonneg_right hC (by positivity))
