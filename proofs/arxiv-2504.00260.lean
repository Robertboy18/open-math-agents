import OMAStatements.S_arxiv_2504_00260

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00260.main := by
  intro I _ C q d independent T A
  have hinj : Function.Injective (T.toAddMonoidHom.comp A) := by
    intro a b h
    exact independent (T.injective h)
  refine ⟨{ le := OMA.S_arxiv_2504_00260.Precedes (T.toAddMonoidHom.comp A),
            lt := fun x y => OMA.S_arxiv_2504_00260.Precedes (T.toAddMonoidHom.comp A) x y ∧
              ¬ OMA.S_arxiv_2504_00260.Precedes (T.toAddMonoidHom.comp A) y x,
            lt_iff_le_not_ge := fun _ _ => Iff.rfl,
            le_refl := ?_, le_trans := ?_, le_antisymm := ?_ }, fun x y => ⟨Iff.rfl, ?_⟩⟩
  · intro x
    exact ⟨0, fun i => by simp, by simp⟩
  · rintro x y z ⟨c1, h1, e1⟩ ⟨c2, h2, e2⟩
    refine ⟨c1 + c2, fun i => ?_, ?_⟩
    · have := h1 i
      have := h2 i
      simp only [Finsupp.add_apply]
      omega
    · rw [map_add, ← e1, ← e2]
      abel
  · rintro x y ⟨c1, h1, e1⟩ ⟨c2, h2, e2⟩
    have h0 : (T.toAddMonoidHom.comp A) (c1 + c2) = 0 := by
      rw [map_add, ← e1, ← e2]
      abel
    have hc : c1 + c2 = 0 := hinj (by rw [h0, map_zero])
    have hc1 : c1 = 0 := by
      ext i
      have := h1 i
      have := h2 i
      have h3 := DFunLike.congr_fun hc i
      simp only [Finsupp.add_apply, Finsupp.zero_apply] at h3 ⊢
      omega
    subst hc1
    rw [map_zero] at e1
    exact (sub_eq_zero.mp e1).symm
  · constructor
    · rintro ⟨c, hc, e⟩
      refine ⟨c, hc, ?_⟩
      rw [← map_sub, e]
      simp
    · rintro ⟨c, hc, e⟩
      refine ⟨c, hc, ?_⟩
      rw [← map_sub] at e
      have := congrArg T e
      simpa using this
