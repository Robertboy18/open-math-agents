import OMAStatements.S_arxiv_1908_06041

theorem spec_sym2 (p q α : ℂ) :
    α ∈ spectrum ℂ (!![p, q; q, p] : Matrix (Fin 2) (Fin 2) ℂ) ↔ α = p + q ∨ α = p - q := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one]
  have hdet : Matrix.det (α • (1 : Matrix (Fin 2) (Fin 2) ℂ) - !![p, q; q, p])
      = (α - (p + q)) * (α - (p - q)) := by
    rw [Matrix.det_fin_two]
    simp [Matrix.sub_apply, Matrix.smul_apply]
    ring
  rw [hdet, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_06041.main := by
  intro a _ha k _h α
  have e : OMA.S_arxiv_1908_06041.intervalDtN a k =
      !![k * (-Complex.cot (2 * (a : ℂ) * k)), k * (Complex.sin (2 * (a : ℂ) * k))⁻¹;
         k * (Complex.sin (2 * (a : ℂ) * k))⁻¹, k * (-Complex.cot (2 * (a : ℂ) * k))] := rfl
  rw [e, spec_sym2]
  constructor
  · rintro (h | h)
    · left; rw [h]; ring
    · right; rw [h]; ring
  · rintro (h | h)
    · left; rw [h]; ring
    · right; rw [h]; ring
