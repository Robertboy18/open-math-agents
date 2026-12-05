import OMAStatements.S_mo_132900

open CategoryTheory

universe v u

lemma OMA.mo132900_aux {C : Type u} [Category.{v} C] {U : Type u} [Category.{v} U]
    (r : C ⥤ U) (P : C)
    (hr : ∀ X : C, Function.Bijective (fun g : P ⟶ X => r.map g))
    {X Y : C} (f : X ⟶ Y) [IsIso (r.map f)] :
    Function.Bijective (fun g : P ⟶ X => g ≫ f) := by
  have hpost : Function.Bijective (fun h : r.obj P ⟶ r.obj X => h ≫ r.map f) := by
    constructor
    · intro h1 h2 h
      exact (cancel_mono (r.map f)).1 h
    · intro k
      exact ⟨k ≫ inv (r.map f), by simp⟩
  have hcomp : Function.Bijective
      ((fun g : P ⟶ Y => r.map g) ∘ (fun g : P ⟶ X => g ≫ f)) := by
    have : ((fun g : P ⟶ Y => r.map g) ∘ (fun g : P ⟶ X => g ≫ f))
        = (fun h : r.obj P ⟶ r.obj X => h ≫ r.map f) ∘ (fun g : P ⟶ X => r.map g) := by
      funext g
      simp
    rw [this]
    exact hpost.comp (hr X)
  exact (Function.Bijective.of_comp_iff' (hr Y) _).1 hcomp

theorem OMA.solution : type_of% @OMA.S_mo_132900.main := by
  intro C D _ _ I J P Q hp hq U V _ _ r s hr hs F G a hu hc
  have h1 : ∀ X, IsIso (a.unit.app X) := fun X =>
    hp _ fun i => by
      have := hu i X
      exact OMA.mo132900_aux (r i) (P i) (hr i) (a.unit.app X)
  have h2 : ∀ Y, IsIso (a.counit.app Y) := fun Y =>
    hq _ fun j => by
      have := hc j Y
      exact OMA.mo132900_aux (s j) (Q j) (hs j) (a.counit.app Y)
  exact a.toEquivalence.isEquivalence_functor
