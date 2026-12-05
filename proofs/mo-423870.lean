import OMAStatements.S_mo_423870

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_423870.main := by
  intro C _ _ F B out
  constructor
  · intro hfin D step hcomp
    obtain ⟨h, hh, huniq⟩ := hfin D.total step
    have hid : D.incl ≫ h = 𝟙 B := by
      obtain ⟨k, _, hk⟩ := hfin B out
      have h1 : D.incl ≫ h = k := by
        apply hk
        rw [Functor.map_comp, ← Category.assoc, hcomp, Category.assoc, hh, Category.assoc]
      have h2 : 𝟙 B = k := by
        apply hk
        simp
      rw [h1, h2]
    refine ⟨⟨h, hid⟩, hh, ?_⟩
    intro t ht
    exact Subtype.ext (huniq t.val ht)
  · intro hD A s
    have hcomp : out ≫ F.map (coprod.inl : B ⟶ B ⨿ A) =
        coprod.inl ≫ coprod.desc (out ≫ F.map coprod.inl) (s ≫ F.map coprod.inr) := by
      rw [coprod.inl_desc]
    obtain ⟨t, ht, huniq⟩ := hD ⟨B ⨿ A, coprod.inl⟩
      (coprod.desc (out ≫ F.map coprod.inl) (s ≫ F.map coprod.inr)) hcomp
    have htv : (coprod.inl : B ⟶ B ⨿ A) ≫ t.val = 𝟙 B := t.property
    refine ⟨coprod.inr ≫ t.val, ?_, ?_⟩
    · have := congrArg (fun x => (coprod.inr : A ⟶ B ⨿ A) ≫ x) ht
      simp only [← Category.assoc, coprod.inr_desc] at this
      simpa [Category.assoc] using this
    · intro h' hh'
      have key : t = ⟨coprod.desc (𝟙 B) h', coprod.inl_desc _ _⟩ := by
        symm
        apply huniq
        apply coprod.hom_ext
        · simp only [coprod.inl_desc_assoc, coprod.inl_desc, Category.assoc, ← Functor.map_comp,
            CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
        · simp only [coprod.inr_desc_assoc, coprod.inr_desc, Category.assoc, ← Functor.map_comp, hh']
      rw [key]
      exact (coprod.inr_desc _ _).symm
