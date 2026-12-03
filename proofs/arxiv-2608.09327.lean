import OMAStatements.S_arxiv_2608_09327

open OMA.S_arxiv_2608_09327 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_09327.main := by
  intro d
  have hc : ConcaveOn ℝ Set.univ (margin (d := d)) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb _
    have h := norm_add_le (a • x.1) (b • y.1)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at h
    simp only [margin, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linarith
  have hcont : Continuous (margin (d := d)) := by
    unfold margin
    fun_prop
  refine ⟨hc, ?_, ?_⟩
  · have h1 : IsOpen {U : EuclideanSpace ℝ (Fin (d + 1)) × ℝ | 0 < U.1 0} :=
      isOpen_lt continuous_const (by fun_prop)
    have h2 : IsOpen {U : EuclideanSpace ℝ (Fin (d + 1)) × ℝ | 0 < margin U} :=
      isOpen_lt continuous_const hcont
    exact h1.inter h2
  · have h2 : Convex ℝ {U : EuclideanSpace ℝ (Fin (d + 1)) × ℝ | 0 < margin U} := by
      have := hc.convex_gt 0
      simpa using this
    have h1 : Convex ℝ {U : EuclideanSpace ℝ (Fin (d + 1)) × ℝ | 0 < U.1 0} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_setOf_eq] at hx hy ⊢
      have : (a • x + b • y).1 0 = a * x.1 0 + b * y.1 0 := by simp
      rw [this]
      rcases ha.eq_or_lt with rfl | ha'
      · have : b = 1 := by linarith
        subst this; simpa using hy
      · have := mul_pos ha' hx
        have := mul_nonneg hb hy.le
        linarith
    exact h1.inter h2
