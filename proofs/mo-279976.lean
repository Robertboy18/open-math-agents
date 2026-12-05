import OMAStatements.S_mo_279976

theorem OMA.solution : type_of% @OMA.S_mo_279976.main := by
  refine ⟨fun {α β} _ _ e => ?_, ?_⟩
  · rw [← e.diam_image, Set.image_univ, e.range_eq_univ]
  · intro a b c d hab hcd
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩
      refine ⟨min (min (x - a) (b - x)) (min (y - c) (d - y)), ?_, ?_, ?_, ?_, ?_⟩
      · exact lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
      · intro z hz
        rw [Real.ball_eq_Ioo] at hz
        have h1 := min_le_left (min (x - a) (b - x)) (min (y - c) (d - y))
        have h2 := min_le_left (x - a) (b - x)
        have h3 := min_le_right (x - a) (b - x)
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      · intro z hz
        rw [Real.ball_eq_Ioo] at hz
        have h1 := min_le_right (min (x - a) (b - x)) (min (y - c) (d - y))
        have h2 := min_le_left (y - c) (d - y)
        have h3 := min_le_right (y - c) (d - y)
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      · exact Isometry.of_dist_eq fun u v => by simp [Real.dist_eq]
      · ext z
        simp only [Set.mem_image, Real.ball_eq_Ioo, Set.mem_Ioo]
        constructor
        · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨hz1, hz2⟩
          exact ⟨z - (y - x), ⟨by linarith, by linarith⟩, by ring⟩
    · exact Real.diam_Ioo hab.le
    · exact Real.diam_Ioo hcd.le
    · intro h
      rw [Real.diam_Ioo hab.le, Real.diam_Ioo hcd.le]
      exact h
