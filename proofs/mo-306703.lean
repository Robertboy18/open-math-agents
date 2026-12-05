import OMAStatements.S_mo_306703


theorem OMA.solution : type_of% @OMA.S_mo_306703.main := by
  intro A B C h
  have hi : AffineIndependent ℝ ![A, B, C] := affineIndependent_iff_not_collinear_set.2 h
  have htop : affineSpan ℝ (Set.range ![A, B, C]) = ⊤ := by
    rw [hi.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨![A, B, C], hi⟩
  refine ⟨s.circumsphere, ⟨s.mem_circumsphere 0, s.mem_circumsphere 1, s.mem_circumsphere 2⟩, ?_⟩
  rintro S ⟨hA, hB, hC⟩
  refine s.circumsphere_unique_dist_eq.2 S ⟨?_, ?_⟩
  · have : affineSpan ℝ (Set.range s.points) = ⊤ := htop
    rw [this]; exact AffineSubspace.mem_top ℝ _ _
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hA
    · exact hB
    · exact hC
