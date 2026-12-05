import OMAStatements.S_mo_357497

open OMA.S_mo_357497

lemma colMat_step (x y z : Fin 2 → ℤ) (s : ℤ) (hs : IsUnit s)
    (hx : (colMat x y).det = s) (hz : (colMat y z).det = -s) :
    ∃ m : ℤ, (colMat x y)⁻¹ * colMat y z = !![0, 1; 1, m] := by
  have h := hx
  simp only [colMat, Matrix.det_fin_two_of] at h hz
  have h₀ : y 1 * y 0 + -y 0 * y 1 = 0 := by ring
  have h₁ : y 1 * z 0 + -y 0 * z 1 = s := by linear_combination -hz
  have h₂ : -x 1 * y 0 + x 0 * y 1 = s := by linear_combination h
  refine ⟨Ring.inverse s * (-x 1 * z 0 + x 0 * z 1), ?_⟩
  rw [Matrix.inv_def, hx, Matrix.smul_mul]
  simp only [colMat, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two, h₀, h₁, h₂]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, smul_eq_mul, Ring.inverse_mul_cancel s hs]

theorem OMA.solution : type_of% @OMA.S_mo_357497.main := by
  intro n v hv k hk hkn
  apply colMat_step _ _ _ ((-1 : ℤ) ^ k) (isUnit_neg_one.pow k)
  · exact hv k hk (by omega)
  · simpa [pow_succ] using hv (k + 1) (by omega) hkn
