import OMAStatements.S_mo_262061
import Mathlib.Tactic

lemma modSevenObstruction : ∀ t : ZMod 7, t ^ 2 ≠ 5 := by decide

lemma noRootSeven [Fact (Nat.Prime 7)] (x : ℚ_[7]) :
    x ^ 2 - 3 * x + 1 ≠ 0 := by
  intro hx
  let y : ℚ_[7] := 2 * x - 3
  have hy : y ^ 2 = 5 := by
    dsimp [y]
    linear_combination 4 * hx
  have hb : ‖(5 : ℚ_[7])‖ ≤ 1 := (5 : ℤ_[7]).2
  have hsq : ‖y‖ ^ 2 ≤ 1 := by
    rw [← norm_pow, hy]
    exact hb
  let z : ℤ_[7] := ⟨y, by nlinarith [sq_nonneg (‖y‖ - 1)]⟩
  have hz : z ^ 2 = 5 := by
    apply PadicInt.ext
    exact hy
  let f : ℤ_[7] →+* ZMod 7 := PadicInt.toZMod
  have hf : (f z) ^ 2 = 5 := by
    simpa only [map_pow, map_ofNat] using congrArg f hz
  exact modSevenObstruction (f z) hf

theorem OMA.solution : type_of% @OMA.S_mo_262061.main := by
  intro inst
  refine ⟨noRootSeven, ?_⟩
  rintro ⟨x, v, hv, he⟩
  have h₀ : 2 * v 0 + v 1 = x * v 0 := by
    simpa [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two] using congrFun he 0
  have h₁ : v 0 + v 1 = x * v 1 := by
    simpa [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two] using congrFun he 1
  have hprod : (x ^ 2 - 3 * x + 1) * v 1 = 0 := by
    linear_combination (2 - x) * h₁ - h₀
  have hb := (mul_eq_zero.mp hprod).resolve_left (noRootSeven x)
  have ha : v 0 = 0 := by simpa [hb] using h₁
  apply hv
  funext i
  fin_cases i <;> assumption
