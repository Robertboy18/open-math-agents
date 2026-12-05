import OMAStatements.S_mo_408788

open OMA.S_mo_408788

lemma presentation_inv_iff {M : Type} [Monoid M] (i : M → M) :
    groupPresentation.Satisfies (groupAction i) ↔
      ∀ x, i x * x = 1 ∧ x * i x = 1 := by
  constructor
  · intro h x
    exact ⟨h 1 GEqn.leftInv (fun _ => x), h 1 GEqn.rightInv (fun _ => x)⟩
  · intro h n e x
    change GEqn n at e
    cases e with
    | assoc => exact mul_assoc (x 0) (x 1) (x 2)
    | leftUnit => exact one_mul (x 0)
    | rightUnit => exact mul_one (x 0)
    | leftInv => exact (h (x 0)).1
    | rightInv => exact (h (x 0)).2

theorem OMA.solution : type_of% @OMA.S_mo_408788.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P b u _
    refine ⟨fun n _ x => ∑ i : Fin n, x i, ?_, ?_, ?_, ?_, ?_⟩
    · exact Fin.sum_univ_one
    · intro n σ o x
      exact (Equiv.sum_comp σ x).symm
    · intro n k m e o p x
      exact (e.sum_comp x).symm.trans
        (Fintype.sum_sigma' (fun i j => x (e ⟨i,j⟩)))
    · exact Fin.sum_univ_two
    · intro x
      simp
  · rintro ⟨i, h⟩
    have := h 1
    omega
  · intro Op V W A t s a x
    induction t with
    | var v => rfl
    | app n o t ih => simp only [Term.subst, Term.eval, ih]
  · intro M inst
    constructor
    · intro h
      have hex := fun x => isUnit_iff_exists.mp (h x)
      choose i hi using hex
      refine ⟨i, (presentation_inv_iff i).2 (fun x => ⟨(hi x).2, (hi x).1⟩), ?_⟩
      intro j hj
      funext x
      exact left_inv_eq_right_inv (((presentation_inv_iff j).1 hj x).1) (hi x).1
    · rintro ⟨i, hi, _⟩ x
      obtain ⟨hl, hr⟩ := (presentation_inv_iff i).1 hi x
      exact isUnit_iff_exists.mpr ⟨i x, hr, hl⟩
  · intro M N instM instN f i j hi hj x
    apply left_inv_eq_right_inv _ (((presentation_inv_iff j).1 hj (f x)).2)
    rw [← map_mul, ((presentation_inv_iff i).1 hi x).1, map_one]
