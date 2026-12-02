import OMAStatements.S_mo_233788

theorem OMA.solution : type_of% @OMA.S_mo_233788.main := by
  intro X K tX tK hcompact hhaus ι hι f
  have hs : IsClosed ((Set.range ι)ᶜ) := hι.isOpen_range.isClosed_compl
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hs f
  refine ⟨F, ?_⟩
  intro ξ
  exact DFunLike.congr_fun hF ξ
