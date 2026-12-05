import OMAStatements.S_mo_410460

theorem OMA.solution : type_of% @OMA.S_mo_410460.main := by
  intro E Y _ _ _ _ F D e₁ e₂ P₁ P₂ hF0 hF he₁0 he₂0 he₁ he₂ hP₁0 hP₂0 hP₁ hP₂
  have chart (e : E → E) (P : E → Y →L[ℝ] Y)
      (he0 : e 0 = 0) (he : HasFDerivAt e (ContinuousLinearMap.id ℝ E) 0)
      (hP0 : P 0 = ContinuousLinearMap.id ℝ Y) (hP : DifferentiableAt ℝ P 0) :
      HasFDerivAt (fun ξ => P ξ (F (e ξ))) D 0 := by
    have hf : HasFDerivAt F D (e 0) := he0.symm ▸ hF
    have hc : HasFDerivAt (F ∘ e) (D.comp (ContinuousLinearMap.id ℝ E)) 0 := by
      first | exact hf.comp 0 he | exact hf.comp he
    simpa [Function.comp_def, he0, hF0, hP0, ContinuousLinearMap.comp_id] using
      hP.hasFDerivAt.clm_apply hc
  exact ⟨chart e₁ P₁ he₁0 he₁ hP₁0 hP₁, chart e₂ P₂ he₂0 he₂ hP₂0 hP₂⟩
