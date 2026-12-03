import OMAStatements.S_arxiv_2610_34398

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_34398.main := by
  intro k R _ _ _ _ T T₀ _ g hg
  refine ⟨⟨T₀, hg.1, 𝟙 T₀, inferInstance⟩, ?_⟩
  rintro X ⟨Y, hY, p, hp⟩ h
  have hsurj : Function.Surjective p := (ModuleCat.epi_iff_surjective p).mp hp
  obtain ⟨y, hy⟩ := hsurj (h (1 : R))
  obtain ⟨v', hv'⟩ := hg.2 Y hY (ModuleCat.ofHom (LinearMap.toSpanSingleton R Y y))
  refine ⟨v' ≫ p, ?_⟩
  rw [← Category.assoc, hv']
  ext
  simp [hy]
