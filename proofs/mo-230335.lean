import OMAStatements.S_mo_230335

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_230335.main := by
  intro P Q A B m hA hB hP hQ
  rw [Polynomial.coeff_mul]
  calc
    _ ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, |P.coeff ij.1 * Q.coeff ij.2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, A * B := by
      apply Finset.sum_le_sum
      intro ij _
      rw [abs_mul]
      exact mul_le_mul (hP ij.1) (hQ ij.2) (abs_nonneg _) hA
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]
