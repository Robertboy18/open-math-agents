import OMAStatements.S_mo_474694
import Mathlib.Algebra.Ring.Parity

theorem OMA.solution : type_of% @OMA.S_mo_474694.main := by
  intro K inst hchar m A horth hsq
  apply Nat.not_odd_iff_even.mp
  intro hm
  have h₁ := congrArg Matrix.det horth
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h₁
  have h₂ := congrArg Matrix.det hsq
  simp only [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, Fintype.card_fin,
    mul_one, hm.neg_one_pow] at h₂
  apply hchar
  calc
    (2 : K) = 1 + 1 := one_add_one_eq_two.symm
    _ = -1 + 1 := congrArg (fun x : K => x + 1) (h₁.symm.trans h₂)
    _ = 0 := neg_add_cancel _
