import OMAStatements.S_arxiv_2401_14927

open Polynomial

lemma OMA.S_arxiv_2401_14927.aux_symm {n : ℕ} (a : OMA.S_arxiv_2401_14927.VertexPair n → ℕ) :
    (OMA.S_arxiv_2401_14927.reducedLaplacian a).transpose =
      OMA.S_arxiv_2401_14927.reducedLaplacian a := by
  unfold OMA.S_arxiv_2401_14927.reducedLaplacian
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

lemma OMA.S_arxiv_2401_14927.aux_det_nonneg {n : ℕ} (a : OMA.S_arxiv_2401_14927.VertexPair n → ℕ) :
    0 ≤ (OMA.S_arxiv_2401_14927.reducedLaplacian a).det := by
  have h1 : (Matrix.diagonal (fun e => (a e : ℝ))).PosSemidef :=
    Matrix.PosSemidef.diagonal (fun e => Nat.cast_nonneg (a e))
  have h2 := h1.mul_mul_conjTranspose_same (OMA.S_arxiv_2401_14927.incidence n)
  exact h2.det_nonneg

lemma OMA.S_arxiv_2401_14927.aux_poly {n : ℕ} (a : OMA.S_arxiv_2401_14927.VertexPair n → ℕ) :
    OMA.S_arxiv_2401_14927.graphPolynomial a =
      (1 + X) ^ n * C (OMA.S_arxiv_2401_14927.reducedLaplacian a).det := by
  unfold OMA.S_arxiv_2401_14927.graphPolynomial
  simp only
  rw [← Matrix.transpose_map, OMA.S_arxiv_2401_14927.aux_symm]
  have : (OMA.S_arxiv_2401_14927.reducedLaplacian a).map (C : ℝ →+* ℝ[X]) +
      (X : ℝ[X]) • (OMA.S_arxiv_2401_14927.reducedLaplacian a).map (C : ℝ →+* ℝ[X]) =
      (1 + X : ℝ[X]) • (OMA.S_arxiv_2401_14927.reducedLaplacian a).map (C : ℝ →+* ℝ[X]) := by
    rw [add_smul, one_smul]
  rw [this, Matrix.det_smul, Fintype.card_fin]
  congr 1
  exact (RingHom.map_det (C : ℝ →+* ℝ[X]) _).symm

lemma OMA.S_arxiv_2401_14927.aux_coeff {n : ℕ} (a : OMA.S_arxiv_2401_14927.VertexPair n → ℕ)
    (k : ℕ) : (OMA.S_arxiv_2401_14927.graphPolynomial a).coeff k =
      (n.choose k : ℝ) * (OMA.S_arxiv_2401_14927.reducedLaplacian a).det := by
  rw [OMA.S_arxiv_2401_14927.aux_poly, Polynomial.coeff_mul_C, add_comm,
    Polynomial.coeff_X_add_one_pow]

lemma OMA.S_arxiv_2401_14927.aux_norm {n : ℕ} (a : OMA.S_arxiv_2401_14927.VertexPair n → ℕ)
    (k : ℕ) (hk : k ≤ n) :
    OMA.S_arxiv_2401_14927.normalizedCoeff (OMA.S_arxiv_2401_14927.graphPolynomial a) n k =
      (OMA.S_arxiv_2401_14927.reducedLaplacian a).det := by
  unfold OMA.S_arxiv_2401_14927.normalizedCoeff
  rw [OMA.S_arxiv_2401_14927.aux_coeff]
  have h : (n.choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk).ne'
  field_simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_14927.main := by
  intro n a _
  refine ⟨fun k _ => ?_, fun k hk0 hkn => ?_⟩
  · rw [OMA.S_arxiv_2401_14927.aux_coeff]
    exact mul_nonneg (Nat.cast_nonneg _) (OMA.S_arxiv_2401_14927.aux_det_nonneg a)
  · rw [OMA.S_arxiv_2401_14927.aux_norm a (k + 1) (by omega),
      OMA.S_arxiv_2401_14927.aux_norm a (k - 1) (by omega),
      OMA.S_arxiv_2401_14927.aux_norm a k (by omega)]
    exact le_of_eq (by ring)
