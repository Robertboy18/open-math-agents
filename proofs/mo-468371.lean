import OMAStatements.S_mo_468371
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod

open OMA.S_mo_468371
open Filter Topology Asymptotics

lemma registry_fst_diff : Differentiable ℂ (Prod.fst : ℂ × ℂ → ℂ) := by
  intro x
  refine ⟨ContinuousLinearMap.fst ℂ ℂ ℂ, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp [Asymptotics.isLittleO_zero]

lemma registry_exp_zero : deriv Complex.exp 0 = 1 := by
  apply HasDerivAt.deriv
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hb := Metric.ball_mem_nhds (0 : ℂ) (lt_min zero_lt_one hc)
  filter_upwards [hb] with z hz
  have hz' : ‖z‖ < min 1 c := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have he := Complex.norm_exp_sub_one_sub_id_le (lt_of_lt_of_le hz' (min_le_left _ _)).le
  simpa [pow_two] using he.trans (by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (le_trans hz'.le (min_le_right _ _)) (norm_nonneg z))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468371.main) := by
  intro h
  have e := congrFun (h.1 (Prod.fst : ℂ × ℂ → ℂ) registry_fst_diff) ((0, 0) : ℂ × ℂ)
  norm_num [U, V, dx, dy, deriv_id'', registry_exp_zero] at e
