import OMAStatements.S_mo_410147

open OMA.S_mo_410147

lemma mo410147_key_norm (μ L : ℂ) (hμ : μ ≠ 0) (p q : ℝ) :
    peripheralLength μ L p q = ‖μ‖ * ‖(p : ℂ) + (q : ℂ) * (L / μ)‖ := by
  unfold peripheralLength
  rw [← norm_mul]
  congr 1
  field_simp

lemma mo410147_sq_norm (w : ℂ) (p q : ℝ) :
    ‖(p : ℂ) + (q : ℂ) * w‖ ^ 2 = (p + q * w.re) ^ 2 + (q * w.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_410147.main := by
  intro K σ vol inj μ L E c₁ c₂ hA hμ hsig h6
  have hμ0 : ∀ k, μ k ≠ 0 := fun k h => by
    have := hμ k
    rw [h, norm_zero] at this
    linarith
  refine ⟨?_, ?_⟩
  · intro k p q hpq hE
    have hlen := h6 k p q hpq hE
    rw [mo410147_key_norm _ _ (hμ0 k)] at hlen
    set w := L k / μ k with hw
    have h1 : |(p : ℝ) + (q : ℝ) * w.re| ≤ 6 := by
      have hre : (((p : ℝ) : ℂ) + ((q : ℝ) : ℂ) * w).re = (p : ℝ) + q * w.re := by simp
      have h2 := Complex.abs_re_le_norm (((p : ℝ) : ℂ) + ((q : ℝ) : ℂ) * w)
      rw [hre] at h2
      have hn := norm_nonneg (((p : ℝ) : ℂ) + ((q : ℝ) : ℂ) * w)
      nlinarith [hμ k]
    refine ⟨h1, fun hq => ?_⟩
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    have heq : (p : ℝ) / q + 2 * σ k = ((p : ℝ) + q * w.re) / q + (2 * σ k - w.re) := by
      field_simp
      ring
    rw [heq]
    calc _ ≤ |((p : ℝ) + q * w.re) / q| + |2 * (σ k : ℝ) - w.re| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_div]
        gcongr
        exact hsig k
  · intro k
    have hS : ∀ p q : ℝ, surgeryForm (μ k) (L k) p q = ‖μ k‖ ^ 2 / cuspArea (μ k) (L k) *
        ((p + q * (L k / μ k).re) ^ 2 + (q * (L k / μ k).im) ^ 2) := by
      intro p q
      unfold surgeryForm
      rw [mo410147_key_norm _ _ (hμ0 k), mul_pow, mo410147_sq_norm]
      ring
    have h10 : surgeryForm (μ k) (L k) 1 0 = ‖μ k‖ ^ 2 / cuspArea (μ k) (L k) := by
      rw [hS]
      ring
    have hpos : 0 < ‖μ k‖ ^ 2 / cuspArea (μ k) (L k) := by
      have := hA k
      have := hμ k
      positivity
    refine ⟨fun p q => by rw [hS, h10], ?_⟩
    rw [hS 1 1, hS 1 (-1), h10, eq_div_iff (by positivity)]
    ring
