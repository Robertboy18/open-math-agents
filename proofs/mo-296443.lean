import OMAStatements.S_mo_296443

theorem OMA.solution : type_of% @OMA.S_mo_296443.main := by
  rintro ⟨e, he⟩
  let χ : OMA.S_mo_296443.H (OMA.S_mo_296443.L × OMA.S_mo_296443.L) :=
    (Int.castAddHom ℂ).comp ((AddMonoidHom.fst ℤ ℤ).comp
      (AddMonoidHom.snd OMA.S_mo_296443.L OMA.S_mo_296443.L))
  have h1 : χ.comp OMA.S_mo_296443.shear = χ := e.injective (he χ)
  have h2 := DFunLike.congr_fun h1 ((1, 0), (0, 0))
  simp [χ, OMA.S_mo_296443.shear] at h2
