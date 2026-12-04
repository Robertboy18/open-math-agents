import OMAStatements.S_mo_416091

namespace OMA.Sol416091

open scoped Matrix.Norms.L2Operator
open OMA.S_mo_416091

lemma entry_le (A : Mat) (i j : Fin 2) : ‖A i j‖ ≤ ‖A‖ := by
  have h := A.l2_opNorm_mulVec (WithLp.toLp 2 (Pi.single j 1))
  have h2 := PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin 2) ℂ).symm
    (Matrix.mulVec A (WithLp.toLp 2 (Pi.single j (1:ℂ))).ofLp)) i
  simp at h h2
  exact h2.trans h

lemma trace_re (A : Mat) : (A * star A).trace.re =
    Complex.normSq (A 0 0) + Complex.normSq (A 0 1) + Complex.normSq (A 1 0)
      + Complex.normSq (A 1 1) := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_conj]
  ring

lemma k_star (g : ℤ) : star (!![0, 2; 2, 2 * (g : ℂ)] : Mat) = !![0, 2; 2, 2 * (g : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]

end OMA.Sol416091

open scoped Matrix.Norms.L2Operator
theorem OMA.solution : type_of% @OMA.S_mo_416091.main := by
  refine ⟨!![0, 0; 2, 0], !![1, 0; 0, 0], fun g => !![0, 2; 2, 2 * (g : ℂ)],
    ⟨0, by norm_num, fun g => ?_⟩, ?_⟩
  · have h0 : (!![0, 0; 2, 0] - !![0, 2; 2, 2 * (g : ℂ)] * !![1, 0; 0, 0] :
        OMA.S_mo_416091.Mat) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    simp [h0, OMA.S_mo_416091.traceNorm]
  · rintro ⟨k', B, h⟩
    obtain ⟨g, hg⟩ : ∃ g : ℤ, (2 * B + 5 : ℝ) < g := exists_int_gt _
    obtain ⟨hmem, htr, hB⟩ := h g
    have hk : (!![0, 2; 2, 2 * (g : ℂ)] : OMA.S_mo_416091.Mat) ∈
        ({!![0, 2; 2, 2 * (g : ℂ)], star (!![0, 2; 2, 2 * (g : ℂ)] : OMA.S_mo_416091.Mat)} :
          Set OMA.S_mo_416091.Mat).centralizer := by
      intro y hy
      rw [OMA.Sol416091.k_star] at hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hy
      rw [hy]
    have hc := hmem _ hk
    set x := k' g with hx
    have e00 := congrFun (congrFun hc 0) 0
    have e01 := congrFun (congrFun hc 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01
    have hd : x 1 1 = x 0 0 + x 1 0 * g := by linear_combination e01 / 2 - (g : ℂ) * e00 / 2
    have a00 : (!![0, 0; 2, 0] - x * !![1, 0; 0, 0] : OMA.S_mo_416091.Mat) 0 0 = -(x 0 0) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have a01 : (!![0, 0; 2, 0] - x * !![1, 0; 0, 0] : OMA.S_mo_416091.Mat) 0 1 = 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have a10 : (!![0, 0; 2, 0] - x * !![1, 0; 0, 0] : OMA.S_mo_416091.Mat) 1 0 = 2 - x 1 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have a11 : (!![0, 0; 2, 0] - x * !![1, 0; 0, 0] : OMA.S_mo_416091.Mat) 1 1 = 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [OMA.S_mo_416091.traceNorm, Real.sqrt_lt' (by norm_num), OMA.Sol416091.trace_re,
      a00, a01, a10, a11, Complex.normSq_neg, Complex.normSq_zero, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq] at htr
    have hn1 := OMA.Sol416091.entry_le x 1 1
    have hp0 := norm_nonneg (x 0 0)
    have hp1 := norm_nonneg (2 - x 1 0)
    have ha : ‖x 0 0‖ < 2 := by nlinarith
    have hb : ‖2 - x 1 0‖ < 3 / 2 := by nlinarith
    have h2 : ‖(2 : ℂ)‖ ≤ ‖2 - x 1 0‖ + ‖x 1 0‖ := by
      calc ‖(2 : ℂ)‖ = ‖(2 - x 1 0) + x 1 0‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    have h2' : ‖(2 : ℂ)‖ = 2 := by simp
    have hc : 1 / 2 < ‖x 1 0‖ := by linarith
    have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
    have hgpos : (0 : ℝ) < g := by linarith
    have hgn : ‖((g : ℤ) : ℂ)‖ = (g : ℝ) := by
      rw [Complex.norm_intCast, abs_of_pos hgpos]
    have hm : ‖x 1 0 * (g : ℂ)‖ ≤ ‖x 1 1‖ + ‖x 0 0‖ := by
      calc ‖x 1 0 * (g : ℂ)‖ = ‖x 1 1 - x 0 0‖ := by rw [hd]; ring_nf
        _ ≤ _ := norm_sub_le _ _
    rw [norm_mul, hgn] at hm
    nlinarith
