import OMAStatements.S_mo_301132

theorem OMA.solution : type_of% @OMA.S_mo_301132.main := by
  intro E M P _ _ _ _ _ _ _ _ _ c x hc
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    have h : fderiv ℝ c x = 0 := by
      have h1 : c =ᶠ[nhds x] fun _ => m := hm
      rw [h1.fderiv_eq, fderiv_fun_const]
      rfl
    rw [h]
    exact LinearMap.range_zero
  · rw [fderiv_id]
    exact LinearMap.range_id
  · intro g p hg hgp
    subst hgp
    rw [fderiv_comp p hc hg]
    exact LinearMap.range_comp _ _
