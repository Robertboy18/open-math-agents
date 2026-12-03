import OMAStatements.S_mo_405202
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_405202.main := by
  intro F G hF hG x hx
  obtain ⟨hFn, hFt⟩ := hF x hx
  obtain ⟨hGn, hGt⟩ := hG x hx
  rw [hx, one_pow]
  let a : ℝ := inner ℝ (F x) (G x)
  let v := (-1 : ℝ) • F x + (2 * a) • G x
  change ‖v‖ = 1 ∧ inner ℝ v x = 0
  constructor
  · have hcross : inner ℝ (G x) (F x) = a := by
      exact real_inner_comm _ _
    have hv : inner ℝ v v = 1 := by
      dsimp only [v]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right]
      simp only [real_inner_self_eq_norm_sq, hFn, hGn, hcross]
      dsimp only [a]
      ring
    rw [real_inner_self_eq_norm_sq] at hv
    nlinarith [norm_nonneg v]
  · dsimp only [v]
    simp only [inner_add_left, real_inner_smul_left, hFt, hGt, mul_zero, add_zero]
