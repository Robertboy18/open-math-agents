import OMAStatements.S_mo_290855

open OMA.S_mo_290855 in
lemma octGram_eq (x y : Oct) : octGram x y = (columns x).transpose * columns y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [octGram, polar, P, octJ, octMul, octStar, columns, coeff, Matrix.mul_apply,
      Fin.sum_univ_succ] <;> ring

lemma fromBlocks_sub' {l m n o : Type} (A A' : Matrix n l ℝ) (B B' : Matrix n m ℝ) (C C' : Matrix o l ℝ)
    (D D' : Matrix o m ℝ) :
    Matrix.fromBlocks A B C D - Matrix.fromBlocks A' B' C' D' =
      Matrix.fromBlocks (A - A') (B - B') (C - C') (D - D') := by
  simp only [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]

open OMA.S_mo_290855 in
lemma tangent_triple (A B C : Matrix (Fin 4) (Fin 2) ℝ) :
    OMA.S_mo_290855.comm (OMA.S_mo_290855.comm (Matrix.fromBlocks 0 (-A.transpose) A 0) (Matrix.fromBlocks 0 (-B.transpose) B 0))
      (Matrix.fromBlocks 0 (-C.transpose) C 0 : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ) =
    Matrix.fromBlocks 0
      (-(B * (A.transpose * C) - A * (B.transpose * C) + C * (A.transpose * B - B.transpose * A)).transpose)
      (B * (A.transpose * C) - A * (B.transpose * C) + C * (A.transpose * B - B.transpose * A)) 0 := by
  unfold OMA.S_mo_290855.comm
  simp only [Matrix.fromBlocks_multiply, fromBlocks_sub', Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero, sub_zero, zero_sub, sub_self]
  congr 1
  · simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_neg, Matrix.mul_assoc, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add, neg_neg]
    abel
  · simp only [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.add_mul, Matrix.mul_add, neg_neg]
    abel

open OMA.S_mo_290855 in
theorem OMA.solution : type_of% @OMA.S_mo_290855.main := by
  intro x y z
  simp only [octGram_eq]
  exact tangent_triple (columns x) (columns y) (columns z)
