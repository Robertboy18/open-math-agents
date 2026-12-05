import OMAStatements.S_mo_422166

theorem OMA.solution : type_of% @OMA.S_mo_422166.main := by
  refine ⟨?_, ?_⟩
  · intro C _ D S obj map hinj hid hcomp
    exact ⟨{ S with
      id_comp := fun {X Y} f => hinj X Y (by rw [hcomp, hid, CategoryTheory.Category.id_comp])
      comp_id := fun {X Y} f => hinj X Y (by rw [hcomp, hid, CategoryTheory.Category.comp_id])
      assoc := fun {W X Y Z} f g h => hinj W Z (by rw [hcomp, hcomp, hcomp, hcomp, CategoryTheory.Category.assoc]) }⟩
  · intro C _ _ D _ _ F _ fData
    exact ⟨CategoryTheory.Monoidal.induced F fData⟩
