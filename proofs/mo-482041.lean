import OMAStatements.S_mo_482041

open OMA.S_mo_482041 in
/-- Number of fixed points, an invariant of the cyclic relation. -/
def OMA.S_mo_482041.fixCount : Trace → ℕ :=
  Quot.lift (fun e : Endos => Fintype.card {i : D e.1 // e.2.val i = i}) (by
    intro x y h
    cases h with
    | swap f g =>
      apply Fintype.card_congr
      exact
        { toFun := fun i => ⟨f.val i.1, congrArg f.val i.2⟩
          invFun := fun j => ⟨g.val j.1, congrArg g.val j.2⟩
          left_inv := fun i => Subtype.ext i.2
          right_inv := fun j => Subtype.ext j.2 })

open OMA.S_mo_482041 in
theorem OMA.solution : type_of% @OMA.S_mo_482041.main := by
  have hc : ∀ n, Countable (Hom n n) := fun n => by unfold Hom; infer_instance
  have hE : Countable Endos := inferInstance
  have hT : Countable Trace := (Quot.mk_surjective (r := Cyclic)).countable
  have hI : Infinite Trace := by
    refine Infinite.of_injective
      (fun n : ℕ => (Quot.mk Cyclic ⟨n, ⟨id, fun i j h => h⟩⟩ : Trace)) ?_
    intro m n h
    have h2 := congrArg fixCount h
    simpa [fixCount] using h2
  exact nonempty_equiv_of_countable
