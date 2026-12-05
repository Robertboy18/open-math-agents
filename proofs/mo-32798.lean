import OMAStatements.S_mo_32798

theorem OMA.solution : type_of% @OMA.S_mo_32798.main := by
  intro V P _ _ _ x y ε μ hε hμ
  have hd : 1 - ε * μ ≠ 0 := by
    have h := mul_pos hε.1 (sub_pos.mpr hμ.2)
    nlinarith [hε.2]
  obtain ⟨u, rfl⟩ : ∃ u : V, x = u +ᵥ y :=
    ⟨x -ᵥ y, (vsub_vadd x y).symm⟩
  refine ⟨((1 - ε) / (1 - ε * μ)) • u +ᵥ y, ?_⟩
  apply AffineMap.ext
  intro p
  obtain ⟨v, rfl⟩ : ∃ v : V, p = v +ᵥ y :=
    ⟨p -ᵥ y, (vsub_vadd p y).symm⟩
  simp only [AffineMap.comp_apply, AffineMap.homothety_apply, vadd_vsub,
    vadd_vsub_vadd_cancel_right, ← add_vadd]
  apply congrArg (fun t : V => t +ᵥ y)
  match_scalars <;> field_simp [hd] <;> ring
