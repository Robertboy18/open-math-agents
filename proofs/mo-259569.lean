import OMAStatements.S_mo_259569
import Mathlib

open Real Filter Topology

lemma mo259569_term (n : ℕ) :
    (2 : ℝ) ^ (n + 1) * sin (π / 2 ^ (n + 1)) * (1 - cos (π / 2 ^ (n + 1))) =
      (2 : ℝ) ^ (n + 1) * sin (π / 2 ^ (n + 1)) - (2 : ℝ) ^ n * sin (π / 2 ^ n) := by
  have h : π / 2 ^ n = 2 * (π / 2 ^ (n + 1)) := by
    rw [pow_succ]; field_simp
  rw [h, sin_two_mul, pow_succ]
  ring

lemma mo259569_partial (N : ℕ) :
    ∑ n ∈ Finset.range N, (2 : ℝ) ^ (n + 1) * sin (π / 2 ^ (n + 1)) *
      (1 - cos (π / 2 ^ (n + 1))) = (2 : ℝ) ^ N * sin (π / 2 ^ N) := by
  simp_rw [mo259569_term]
  rw [Finset.sum_range_sub (fun n => (2 : ℝ) ^ n * sin (π / 2 ^ n))]
  simp

lemma mo259569_lim :
    Tendsto (fun N : ℕ => (2 : ℝ) ^ N * sin (π / 2 ^ N)) atTop (𝓝 π) := by
  have hd : Tendsto (fun t : ℝ => t⁻¹ • (sin (0 + t) - sin 0)) (𝓝[≠] 0) (𝓝 (cos 0)) :=
    (Real.hasDerivAt_sin 0).tendsto_slope_zero
  simp only [zero_add, sin_zero, sub_zero, cos_zero, smul_eq_mul] at hd
  have hx0 : Tendsto (fun N : ℕ => π / (2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hx : Tendsto (fun N : ℕ => π / (2 : ℝ) ^ N) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hx0, Eventually.of_forall fun N => ?_⟩
    have : (0 : ℝ) < π / 2 ^ N := by positivity
    exact ne_of_gt this
  have hc := (hd.comp hx).const_mul π
  rw [mul_one] at hc
  refine hc.congr fun N => ?_
  simp only [Function.comp]
  have : (2 : ℝ) ^ N ≠ 0 := by positivity
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_259569.main := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · simp_rw [mo259569_partial]
    exact mo259569_lim
  · intro n
    have h1 : 0 ≤ sin (π / 2 ^ (n + 1)) := by
      apply sin_nonneg_of_nonneg_of_le_pi
      · positivity
      · apply div_le_self pi_pos.le
        exact one_le_pow₀ (by norm_num)
    have h2 : 0 ≤ 1 - cos (π / 2 ^ (n + 1)) := by
      linarith [cos_le_one (π / 2 ^ (n + 1))]
    positivity
