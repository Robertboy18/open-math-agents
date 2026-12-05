import OMAStatements.S_mo_366614

open OMA.S_mo_366614

theorem OMA.solution : type_of% @OMA.S_mo_366614.main := by
  let f : ℂ → ℂ := fun z => (‖z‖ : ℂ)
  have hc : Continuous f := Complex.continuous_ofReal.comp continuous_norm
  have hn : ¬ Differentiable ℂ f := by
    intro h
    have hr : Differentiable ℝ (fun z : ℂ => ‖z‖) :=
      Complex.differentiable_re.comp (h.restrictScalars ℝ)
    exact not_differentiableAt_norm_zero ℂ (hr 0)
  let tr {A : Type} [CommRing A] [Algebra ℂ A] (ε : A →ₐ[ℂ] ℂ) (z w : ℂ) :
      Lift ε z ≃ Lift ε w := {
    toFun := fun a => ⟨a.val + algebraMap ℂ A (w - z), by
      rw [map_add, ε.commutes, Algebra.algebraMap_self_apply, a.property]
      abel⟩
    invFun := fun a => ⟨a.val - algebraMap ℂ A (w - z), by
      rw [map_sub, ε.commutes, Algebra.algebraMap_self_apply, a.property]
      abel⟩
    left_inv := by
      intro a
      apply Subtype.ext
      exact add_sub_cancel_right _ _
    right_inv := by
      intro a
      apply Subtype.ext
      exact sub_add_cancel _ _
  }
  refine ⟨f, hc, hn, fun A _ _ _ ε _ z => tr ε z (f z), ?_, ?_⟩
  · intro A B _ _ _ _ _ _ ε δ hε hδ g hg z a
    change g a.val + algebraMap ℂ B (f z - z) = g (a.val + algebraMap ℂ A (f z - z))
    rw [map_add, g.commutes]
  · intro ε hε z a
    change a.val.snd + 0 = a.val.snd
    exact add_zero _
