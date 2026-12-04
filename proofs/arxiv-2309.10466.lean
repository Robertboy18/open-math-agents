import OMAStatements.S_arxiv_2309_10466

open OMA.S_arxiv_2309_10466 ContinuousMap

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_10466.main := by
  constructor
  · refine ⟨{
      toFun := ContinuousMap.const _ 1
      invFun := ContinuousMap.const _ PUnit.unit
      left_inv := ?_
      right_inv := ?_ }, fun _ => rfl⟩
    · exact ⟨{
        toFun := fun _ => PUnit.unit
        continuous_toFun := continuous_const
        map_zero_left := fun _ => Subsingleton.elim _ _
        map_one_left := fun _ => Subsingleton.elim _ _ }⟩
    · exact ⟨{
        toFun := fun p => unitInterval.symm (p.1 * unitInterval.symm p.2)
        continuous_toFun := by fun_prop
        map_zero_left := by intro x; simp
        map_one_left := by intro x; simp }⟩
  · have hb : edgeBoundary.range = ⊥ := by
      apply LinearMap.range_eq_bot.mpr
      apply LinearMap.ext
      intro x
      change edgeBoundary x = 0
      exact (congrArg (fun y => edgeBoundary y) (Subsingleton.elim x 0)).trans
        edgeBoundary.map_zero
    let e : IntervalH0 ≃ₗ[ℤ] ℤ :=
      (Submodule.quotEquivOfEqBot _ hb).trans LinearEquiv.prodUnique
    refine ⟨⟨e⟩, ?_⟩
    intro h
    obtain ⟨x, hx⟩ := h (e.symm 1)
    rw [show x = 0 from Subsingleton.elim _ _, map_zero] at hx
    have he : (0 : ℤ) = 1 := by simpa using congrArg (fun y => e y) hx
    exact zero_ne_one he
