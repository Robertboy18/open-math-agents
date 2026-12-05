import OMAStatements.S_mo_509860

-- Take α = 0: then Rn 0 is a subsingleton, so f = g and the identity isotopy works.
theorem OMA.solution : type_of% @OMA.S_mo_509860.main := by
  refine ⟨fun _ => 0, ?_⟩
  intro n N _ _ _ _ _ _ f g _ _ _ _
  exact ⟨Prod.snd, Prod.snd, contDiff_snd, contDiff_snd, fun _ _ => ⟨rfl, rfl⟩,
    fun _ => rfl, fun p => Subsingleton.elim _ _⟩
