import OMAStatements.S_mo_74725

open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_74725.main := by
  intro X S f s x
  let i := f.fiberι s
  change IsIso (i.residueFieldMap x)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨(i.residueFieldMap x).hom.injective, ?_⟩
  have h : Function.Surjective (X.residue (i x) ≫ i.residueFieldMap x) := by
    first
    | rw [Scheme.residue_residueFieldMap]
    | rw [Scheme.Hom.residue_residueFieldMap]
    exact ((f.fiber s).residue_surjective x).comp (i.stalkMap_surjective x)
  intro a
  obtain ⟨b, hb⟩ := h a
  exact ⟨X.residue (i x) b, hb⟩
