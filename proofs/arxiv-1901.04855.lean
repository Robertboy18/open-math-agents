import OMAStatements.S_arxiv_1901_04855

lemma oma_iter_compact {f : ℝ → ℝ} (hf : HasCompactSupport f) (j : ℕ) :
    HasCompactSupport (iteratedDeriv j f) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

lemma oma_bump_bounds {c : ℝ} (b : ContDiffBump c) (j : ℕ) :
    ∃ B : ℝ, ∀ x, |iteratedDeriv j (b : ℝ → ℝ) x| ≤ B := by
  have h : ContDiff ℝ j (b : ℝ → ℝ) := b.contDiff
  have hc := ContDiff.continuous_iteratedDeriv' j h
  simpa only [Real.norm_eq_abs] using
    hc.bounded_above_of_compact_support (oma_iter_compact b.hasCompactSupport j)

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_04855.main := by
  intro δ hδ hδ'
  let p : ContDiffBump (1 / 2 : ℝ) :=
    ⟨1 / 2, 1 / 2 + δ, by norm_num, by linarith⟩
  let m : ContDiffBump (1 / 2 : ℝ) :=
    ⟨1 / 2 - δ / 2, 1 / 2, by linarith, by linarith⟩
  refine ⟨p, m, fun _ => p.contDiff, fun _ => m.contDiff, p.hasCompactSupport,
    m.hasCompactSupport, oma_bump_bounds p, oma_bump_bounds m, ?_⟩
  intro x
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hx : x ∈ Set.Icc δ (1 - δ)
    · have hm : m x = 1 := by
        apply m.one_of_mem_closedBall
        rw [Metric.mem_closedBall, Real.dist_eq]
        change |x - 1 / 2| ≤ 1 / 2 - δ / 2
        exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp only [Set.indicator_of_mem hx, hm, le_refl]
    · rw [Set.indicator_of_notMem hx]
      exact m.nonneg
  · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      exact m.le_one
    · have hm : m x = 0 := by
        apply m.zero_of_le_dist
        rw [Real.dist_eq]
        change 1 / 2 ≤ |x - 1 / 2|
        by_contra! hh
        obtain ⟨h₁, h₂⟩ := abs_lt.mp hh
        exact hx ⟨by linarith, by linarith⟩
      simp only [Set.indicator_of_notMem hx, hm, le_refl]
  · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have hp : p x = 1 := by
        apply p.one_of_mem_closedBall
        rw [Metric.mem_closedBall, Real.dist_eq]
        change |x - 1 / 2| ≤ 1 / 2
        exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simp only [Set.indicator_of_mem hx, hp, le_refl]
    · rw [Set.indicator_of_notMem hx]
      exact p.nonneg
  · by_cases hx : x ∈ Set.Icc (-δ) (1 + δ)
    · rw [Set.indicator_of_mem hx]
      exact p.le_one
    · have hp : p x = 0 := by
        apply p.zero_of_le_dist
        rw [Real.dist_eq]
        change 1 / 2 + δ ≤ |x - 1 / 2|
        by_contra! hh
        obtain ⟨h₁, h₂⟩ := abs_lt.mp hh
        exact hx ⟨by linarith, by linarith⟩
      simp only [Set.indicator_of_notMem hx, hp, le_refl]
