import OMAStatements.S_arxiv_2110_14600

open OMA.S_arxiv_2110_14600

lemma orbit_weight_eq {V : Type} (σ : Equiv.Perm V) (w : invariantWeights σ)
    {i j : V} (h : (orbitSetoid σ).r i j) : w.val i = w.val j := by
  change Relation.EqvGen (fun a b : V => σ a = b) i j at h
  induction h with
  | rel a b hab =>
    change σ a = b at hab
    subst b
    exact (w.property a).symm
  | refl a => rfl
  | symm a b h ih => exact ih.symm
  | trans a b c h k ih ik => exact ih.trans ik

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14600.main := by
  intro V _ σ _
  let f : (Quotient (orbitSetoid σ) → ℤ) → invariantWeights σ := fun w =>
    ⟨fun i => w (Quotient.mk (orbitSetoid σ) i), by
      intro i
      apply congrArg w
      apply Eq.symm
      apply Quotient.sound
      exact Relation.EqvGen.rel i (σ i) rfl⟩
  let g : invariantWeights σ → (Quotient (orbitSetoid σ) → ℤ) := fun w =>
    Quotient.lift w.val (fun _ _ h => orbit_weight_eq σ w h)
  refine ⟨{ toFun := f
            invFun := g
            left_inv := ?_
            right_inv := ?_
            map_add' := ?_ }, ?_⟩
  · intro w
    funext q
    refine Quotient.inductionOn q ?_
    intro i
    rfl
  · intro w
    apply Subtype.ext
    rfl
  · intro u v
    rfl
  · intro w i
    rfl
