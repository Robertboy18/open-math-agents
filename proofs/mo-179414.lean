import OMAStatements.S_mo_179414
import Mathlib.Tactic

open OMA.S_mo_179414
open scoped Quaternion

lemma phi_coordinates (b c d : ℝ) (z : ℂ) :
    φ b c d z = ⟨z.re, z.im * b, z.im * c, z.im * d⟩ := by
  change (⟨z.re + z.im * 0, 0 + z.im * b, 0 + z.im * c, 0 + z.im * d⟩ : Quaternion ℝ) = _
  simp

theorem OMA.solution : type_of% @OMA.S_mo_179414.main := by
  intro b c d h
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply QuaternionAlgebra.ext
    · rw [Quaternion.re_mul (q b c d) (q b c d)]
      simp [q]
      nlinarith
    · rw [Quaternion.imI_mul (q b c d) (q b c d)]
      simp [q, mul_comm]
    · rw [Quaternion.imJ_mul (q b c d) (q b c d)]
      simp [q, mul_comm]
    · rw [Quaternion.imK_mul (q b c d) (q b c d)]
      simp [q, mul_comm]
  · intro z w
    apply QuaternionAlgebra.ext
    · rw [Quaternion.re_mul (φ b c d z) (φ b c d w)]
      simp only [phi_coordinates, Complex.mul_re]
      linear_combination z.im * w.im * h
    · rw [Quaternion.imI_mul (φ b c d z) (φ b c d w)]
      simp only [phi_coordinates, Complex.mul_im]
      ring
    · rw [Quaternion.imJ_mul (φ b c d z) (φ b c d w)]
      simp only [phi_coordinates, Complex.mul_im]
      ring
    · rw [Quaternion.imK_mul (φ b c d z) (φ b c d w)]
      simp only [phi_coordinates, Complex.mul_im]
      ring
  · rw [phi_coordinates]
    simp
    rfl
  · intro z hz
    have hz' := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at hz'
    rw [Quaternion.normSq_def', phi_coordinates]
    linear_combination z.im ^ 2 * h - hz'
