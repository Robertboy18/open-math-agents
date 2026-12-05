import OMAStatements.S_mo_371427

theorem OMA.solution : type_of% @OMA.S_mo_371427.main := by
  constructor
  · intro D₁ D₂ h
    apply MvPolynomial.derivation_ext
    intro i
    exact congrFun h i
  · intro f
    refine ⟨MvPolynomial.mkDerivation ℚ f, ?_⟩
    funext i
    exact MvPolynomial.mkDerivation_X ℚ f i
