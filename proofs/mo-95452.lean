import OMAStatements.S_mo_95452

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_95452.main := by
  classical
  intro C inst localF L F i j hL lL lF hF
  have hi {X Y : C} (f : X ⟶ Y) : f ≫ i.app Y = i.app X ≫ L.map f :=
    i.naturality f
  have hj {X Y : C} (f : X ⟶ Y) : f ≫ j.app Y = j.app X ≫ F.map f :=
    j.naturality f
  refine ⟨?_, fun X => (hi (j.app X)).symm, ?_, ?_⟩
  · have hex (X : C) : ∃ k : L.obj X ⟶ F.obj X, i.app X ≫ k = j.app X :=
      (hL X (F.obj X) (lF X)).2 (j.app X)
    choose m hm using hex
    let t : L ⟶ F := {
      app := m
      naturality := by
        intro X Y f
        apply (hL X (F.obj Y) (lF Y)).1
        change i.app X ≫ L.map f ≫ m Y = i.app X ≫ m X ≫ F.map f
        rw [← Category.assoc, ← hi f, Category.assoc, hm Y, hj f,
          ← Category.assoc (i.app X) (m X), hm X]
    }
    refine ⟨t, hm, ?_⟩
    intro s hs
    apply NatTrans.ext
    funext X
    apply (hL X (F.obj X) (lF X)).1
    exact (hs X).trans (hm X).symm
  · intro X
    let Z := F.obj X
    obtain ⟨r, hr⟩ := (hL Z Z (lF X)).2 (𝟙 Z)
    change i.app Z ≫ r = 𝟙 Z at hr
    refine ⟨⟨r, hr, ?_⟩⟩
    apply (hL Z (L.obj Z) (lL Z)).1
    change i.app Z ≫ r ≫ i.app Z = i.app Z ≫ 𝟙 _
    rw [← Category.assoc, hr]
    exact (Category.id_comp (i.app Z)).trans (Category.comp_id (i.app Z)).symm
  · intro X Y a ha
    have comm {T : C} (k : F.obj Y ⟶ F.obj T) :
        j.app X ≫ F.map a ≫ k = a ≫ j.app Y ≫ k := by
      rw [← Category.assoc, ← hj a, Category.assoc]
    have hb (T : C) : Function.Bijective
        (fun k : F.obj Y ⟶ F.obj T => F.map a ≫ k) := by
      constructor
      · intro k k' h
        change F.map a ≫ k = F.map a ≫ k' at h
        apply (hF Y T).1
        apply (ha (F.obj T) (lF T)).1
        change a ≫ j.app Y ≫ k = a ≫ j.app Y ≫ k'
        rw [← comm k, ← comm k', h]
      · intro b
        obtain ⟨c, hc⟩ := (ha (F.obj T) (lF T)).2 (j.app X ≫ b)
        obtain ⟨k, hk⟩ := (hF Y T).2 c
        refine ⟨k, (hF X T).1 ?_⟩
        change j.app X ≫ F.map a ≫ k = j.app X ≫ b
        change j.app Y ≫ k = c at hk
        rw [comm k, hk]
        exact hc
    obtain ⟨g, hg⟩ := (hb X).2 (𝟙 (F.obj X))
    change F.map a ≫ g = 𝟙 _ at hg
    have : IsIso (F.map a) := by
      refine ⟨⟨g, hg, (hb Y).1 ?_⟩⟩
      change F.map a ≫ g ≫ F.map a = F.map a ≫ 𝟙 _
      rw [← Category.assoc, hg, Category.id_comp, Category.comp_id]
    infer_instance
