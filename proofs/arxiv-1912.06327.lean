import OMAStatements.S_arxiv_1912_06327

open OMA.S_arxiv_1912_06327

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_06327.main := by
  intro n E f _ _ x _
  constructor
  · intro hx
    apply Set.Subset.antisymm (fun P hP => hP.1)
    intro P hP
    refine ⟨hP, ?_⟩
    obtain ⟨⟨a, L, hL⟩, hval⟩ := hP
    let c := f x
    have hc : 0 < c := hx
    let K := c⁻¹ • L
    let t := fun y => K y - K x
    let F := fun y => c + c * Real.sin (t y)
    have ht (y) : HasFDerivAt t K y := K.hasFDerivAt.sub_const (K x)
    have hd (y) : HasFDerivAt F (c • (Real.cos (t y) • K)) y :=
      (((ht y).sin.const_smul c).const_add c)
    have hnon (y) : 0 ≤ F y := by
      dsimp only [F]
      nlinarith [mul_nonneg hc.le (show 0 ≤ Real.sin (t y) + 1 by
        linarith [Real.neg_one_le_sin (t y)])]
    refine ⟨F, ⟨?_, ?_, ?_, hnon⟩, ?_⟩
    · exact contDiff_const.add (contDiff_const.mul ((K.contDiff.sub contDiff_const).sin))
    · refine ⟨c + c, fun y => ?_⟩
      rw [abs_of_nonneg (hnon y)]
      dsimp only [F]
      linarith [mul_le_mul_of_nonneg_left (Real.sin_le_one (t y)) hc.le]
    · refine ⟨‖c‖ * ‖K‖, fun y => ?_⟩
      rw [(hd y).fderiv, norm_smul, norm_smul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg K)).trans_eq
        (one_mul _)
    · have htx : t x = 0 := sub_self _
      have hFx : F x = c := by simp [F, htx]
      have hDx : fderiv ℝ F x = L := by
        rw [(hd x).fderiv, htx, Real.cos_zero, one_smul]
        simp [K, smul_smul, hc.ne']
      funext y
      change F x + fderiv ℝ F x (y - x) = P y
      rw [hFx, hDx, map_sub, hL y]
      change f x + (L y - L x) = a + L y
      linarith [hL x]
  · intro hx
    ext P
    constructor
    · rintro ⟨hP, F, hF, hjet⟩
      have hFx : F x = 0 := by
        have hv := congrFun hjet x
        simpa [jet1, hP.2, hx] using hv
      have hmin : IsLocalMin F x :=
        Filter.Eventually.of_forall (fun y => hFx ▸ hF.2.2.2 y)
      apply Set.mem_singleton_iff.mpr
      rw [← hjet]
      funext y
      simp [jet1, hFx, hmin.fderiv_eq_zero]
    · intro hP
      obtain rfl := Set.mem_singleton_iff.mp hP
      refine ⟨⟨⟨0, 0, by simp⟩, by simp [hx]⟩, (fun _ => 0), ?_, ?_⟩
      · refine ⟨contDiff_const, ⟨0, by simp⟩, ⟨0, by simp⟩, by simp⟩
      · funext y
        simp [jet1]
