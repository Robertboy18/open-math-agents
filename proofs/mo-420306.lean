import OMAStatements.S_mo_420306

open CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_420306.main := by
  intro X Y _ _ f e h
  have hr : ∀ x : X, f (e.symm ((e x).1, OMA.S_mo_420306.origin)) = OMA.S_mo_420306.origin := by
    intro x
    rw [← h, e.apply_symm_apply]
  have hc : Continuous (fun x : X =>
      (⟨e.symm ((e x).1, OMA.S_mo_420306.origin), hr x⟩ : {x : X // f x = OMA.S_mo_420306.origin})) :=
    Continuous.subtype_mk (e.symm.continuous.comp
      ((continuous_fst.comp e.continuous).prodMk continuous_const)) hr
  have hfix : ∀ x : {x : X // f x = OMA.S_mo_420306.origin},
      (⟨e.symm ((e x.val).1, OMA.S_mo_420306.origin), hr x.val⟩ :
        {x : X // f x = OMA.S_mo_420306.origin}) = x := by
    intro x
    apply Subtype.ext
    have h2 : ((e x.val).1, OMA.S_mo_420306.origin) = e x.val := by
      apply Prod.ext
      · rfl
      · change OMA.S_mo_420306.origin = (e x.val).2
        rw [h, x.2]
    change e.symm ((e x.val).1, OMA.S_mo_420306.origin) = x.val
    rw [h2, e.symm_apply_apply]
  refine ⟨⟨_, hc⟩, hfix, ?_⟩
  intro H
  let incl : C({x : X // f x = OMA.S_mo_420306.origin}, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcomp : TopCat.ofHom incl ≫ TopCat.ofHom (⟨_, hc⟩ : C(X, {x : X // f x = OMA.S_mo_420306.origin}))
      = 𝟙 (TopCat.of {x : X // f x = OMA.S_mo_420306.origin}) := by
    ext x
    exact congrArg Subtype.val (hfix x)
  have hl : Function.LeftInverse (H.map (TopCat.ofHom incl).op)
      (OMA.S_mo_420306.specialisation (⟨_, hc⟩ : C(X, {x : X // f x = OMA.S_mo_420306.origin})) H) := by
    intro a
    unfold OMA.S_mo_420306.specialisation
    rw [← FunctorToTypes.map_comp_apply, ← op_comp, hcomp]
    simp
  exact hl.injective
