import OMAStatements.S_arxiv_2010_01458

open MeasureTheory OMA.S_arxiv_2010_01458

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01458.main := by
  intro σ a ξ ha hF
  let f : ℝ → ℂ := fun t => σ t * Complex.exp (-(a : ℂ) * t * Complex.I)
  let q := Complex.exp ((ξ : ℂ) * Complex.I)
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hp (b : ℝ) :
      σ (a⁻¹ * ξ + b) * Complex.exp (-(a : ℂ) * b * Complex.I) =
        f (a⁻¹ * ξ + b) * q := by
    dsimp only [f, q]
    rw [mul_assoc (σ (a⁻¹ * ξ + b)), ← Complex.exp_add]
    apply congrArg (fun z : ℂ => σ (a⁻¹ * ξ + b) * Complex.exp z)
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv]
    field_simp [ha'] <;> ring
  have hInt :
      (∫ b : ℝ, σ (a⁻¹ * ξ + b) * Complex.exp (-(a : ℂ) * b * Complex.I)) =
      (∫ t : ℝ, f t) * q := by
    simp_rw [hp]
    rw [integral_mul_const, integral_add_left_eq_self f]
  have hc : 2 * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hprod : 2 * (Real.pi : ℂ) * activationFourier σ a = ∫ t : ℝ, f t := by
    unfold activationFourier
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [hInt, ← hprod, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hc hF), one_mul]
