import OMAStatements.S_mo_214810

open Set MeasureTheory

/-- Every piece of a partition of the unit sphere, moved by an isometry, lies on a sphere
of radius one and hence is Lebesgue-null. -/
lemma OMA.mo214810_piece_null (P : OMA.S_mo_214810.Partition) (c : Bool)
    (g : OMA.S_mo_214810.E ≃ᵢ OMA.S_mo_214810.E) :
    volume (g '' P.piece c) = 0 := by
  have hsub : P.piece c ⊆ OMA.S_mo_214810.unitSphere := by
    rw [← P.cover]
    cases c
    · exact subset_union_left
    · exact subset_union_right
  apply measure_mono_null (image_mono hsub)
  unfold OMA.S_mo_214810.unitSphere
  rw [IsometryEquiv.image_sphere]
  exact Measure.addHaar_sphere volume _ _

theorem OMA.solution : type_of% @OMA.S_mo_214810.main := by
  intro X b k s h
  obtain ⟨-, f, -, -, hne⟩ := h
  apply hne
  have h0 : ∀ j, volume (⋃ i, f j i '' (X (s i)).piece (b (s i))) = 0 := by
    intro j
    exact measure_iUnion_null fun i => OMA.mo214810_piece_null _ _ _
  simp only [h0]
