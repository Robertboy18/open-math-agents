import OMAStatements.S_mo_352320

theorem OMA.solution : type_of% @OMA.S_mo_352320.main := by
  refine ⟨by simp [OMA.S_mo_352320.fiber], fun s hs => ?_⟩
  have h : (Polynomial.C s : Polynomial ℚ) ∈ OMA.S_mo_352320.fiber s := by
    have h1 : (Polynomial.X + Polynomial.C s : Polynomial ℚ) ∈ OMA.S_mo_352320.fiber s :=
      Ideal.subset_span (by simp)
    have h2 : (Polynomial.X : Polynomial ℚ) ∈ OMA.S_mo_352320.fiber s :=
      Ideal.subset_span (by simp)
    have := Ideal.sub_mem _ h1 h2
    simpa using this
  exact Ideal.eq_top_of_isUnit_mem _ h (Polynomial.isUnit_C.mpr (IsUnit.mk0 s hs))
