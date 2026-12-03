import OMAStatements.S_mo_440773

theorem OMA.solution : type_of% @OMA.S_mo_440773.main := by
  intro X _ _ f hf
  classical
  let rep : ConnectedComponents X → X :=
    fun c => Classical.choose (ConnectedComponents.surjective_coe c)
  have hrep (c : ConnectedComponents X) : (rep c : ConnectedComponents X) = c :=
    Classical.choose_spec (ConnectedComponents.surjective_coe c)
  apply (Set.finite_range (fun c : ConnectedComponents X => f (rep c))).subset
  rintro _ ⟨x, rfl⟩
  refine ⟨(x : ConnectedComponents X), hf _ x ?_⟩
  exact ConnectedComponents.coe_eq_coe'.mp (hrep (x : ConnectedComponents X))
