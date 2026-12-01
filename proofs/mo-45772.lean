import OMAStatements.S_mo_45772

lemma card_hom_of_no_simple_copy {G H : Type*} [Group G] [Group H]
    [IsSimpleGroup G] (h : ¬ ∃ K : Subgroup H, Nonempty (G ≃* K)) :
    Nat.card (G →* H) = 1 := by
  have trivialHom (f : G →* H) : f = 1 := by
    have hn : f.ker.Normal := inferInstance
    rcases hn.eq_bot_or_eq_top with hb | ht
    · have hi := (MonoidHom.ker_eq_bot_iff f).mp hb
      exact (h ⟨f.range, ⟨MonoidHom.ofInjective hi⟩⟩).elim
    · exact MonoidHom.ker_eq_top_iff.mp ht
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun f g => (trivialHom f).trans (trivialHom g).symm⟩, ⟨1⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_45772.main := by
  intro G H _ _ _ _ _ _ hGH hHG
  exact (card_hom_of_no_simple_copy hGH).trans (card_hom_of_no_simple_copy hHG).symm
