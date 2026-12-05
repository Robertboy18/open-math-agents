import OMAStatements.S_mo_356057

open CategoryTheory

universe u₁ v₁ u₂ v₂

namespace OMAProof356057

theorem hobj {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (hD : Skeletal D) (F : C ≌ D) (d : D) : F.functor.obj (F.inverse.obj d) = d :=
  hD ⟨F.counitIso.app d⟩

theorem hobj' {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (hC : Skeletal C) (F : C ≌ D) (c : C) : F.inverse.obj (F.functor.obj c) = c :=
  hC ⟨(F.unitIso.app c).symm⟩

noncomputable def invFunctor {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (hD : Skeletal D) (F : C ≌ D) : D ⥤ C where
  obj d := F.inverse.obj d
  map {d d'} f := F.functor.preimage
    (eqToHom (hobj hD F d) ≫ f ≫ eqToHom (hobj hD F d').symm)
  map_id d := by
    apply F.functor.map_injective
    simp
  map_comp f g := by
    apply F.functor.map_injective
    simp

theorem part2 (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
    (hC : Skeletal C) (hD : Skeletal D) (F : C ≌ D) :
    ∃ G : D ⥤ C, F.functor ⋙ G = 𝟭 C ∧ G ⋙ F.functor = 𝟭 D := by
  refine ⟨invFunctor hD F, ?_, ?_⟩
  · refine CategoryTheory.Functor.ext (fun (c : C) => hobj' hC F c) ?_
    intro c c' f
    apply F.functor.map_injective
    simp [invFunctor, eqToHom_map]
    erw [eqToHom_map]
  · refine CategoryTheory.Functor.ext (fun (d : D) => hobj hD F d) ?_
    intro d d' f
    simp [invFunctor]

end OMAProof356057

theorem OMA.solution : type_of% @OMA.S_mo_356057.main := by
  refine ⟨fun C _ => ⟨(skeletonEquivalence C).symm⟩, ?_⟩
  intro C _ D _ hC hD F
  exact OMAProof356057.part2 C D hC hD F
