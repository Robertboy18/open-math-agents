import OMAStatements.S_mo_438057

namespace OMA.MO438057

open OMA.S_mo_438057

lemma prof_mono {c r s : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (hrs : r ≤ s) :
    profile c r ≤ profile c s := by
  unfold profile
  have hs : 0 ≤ s := le_trans hr hrs
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hr hs) (sub_nonneg.mpr hrs),
    mul_nonneg hc.le (mul_nonneg (sub_nonneg.mpr hrs) (add_nonneg hr hs))]

lemma prof_convex {c x y a b : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    profile c (a * x + b * y) ≤ a * profile c x + b * profile c y := by
  obtain rfl : b = 1 - a := by linarith
  have hw : 0 < c + 2 * (a * x + (1 - a) * y) := by positivity
  have key : a * profile c x + (1 - a) * profile c y - profile c (a * x + (1 - a) * y)
      = c * a * (1 - a) * (x * (c + 2 * y) - y * (c + 2 * x)) ^ 2
        / (2 * (c + 2 * x) * (c + 2 * y) * (c + 2 * (a * x + (1 - a) * y))) := by
    unfold profile
    field_simp
    ring
  have : 0 ≤ c * a * (1 - a) * (x * (c + 2 * y) - y * (c + 2 * x)) ^ 2
        / (2 * (c + 2 * x) * (c + 2 * y) * (c + 2 * (a * x + (1 - a) * y))) := by
    positivity
  linarith

lemma lower_alg {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    profile c r ≤ (3 * c / (3 * c + 2 * r)) * r ^ 2 / 2
      - (3 * c / (3 * c + 2 * r)) ^ 2 * (r ^ 3 / c) / 6 := by
  have key : (3 * c / (3 * c + 2 * r)) * r ^ 2 / 2
      - (3 * c / (3 * c + 2 * r)) ^ 2 * (r ^ 3 / c) / 6 - profile c r
      = c * r ^ 3 * (9 * c + 2 * r) / (2 * (3 * c + 2 * r) ^ 2 * (c + 2 * r)) := by
    unfold profile
    have h1 : 0 < 3 * c + 2 * r := by positivity
    have h2 : 0 < c + 2 * r := by positivity
    field_simp
    ring
  have : 0 ≤ c * r ^ 3 * (9 * c + 2 * r) / (2 * (3 * c + 2 * r) ^ 2 * (c + 2 * r)) := by
    positivity
  linarith

end OMA.MO438057

open OMA.S_mo_438057 OMA.MO438057
theorem OMA.solution : type_of% @OMA.S_mo_438057.main := by
  intro n A c V hc hcube hV0 hV hlow
  refine ⟨⟨convex_univ, ?_⟩, ?_⟩
  · intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    have htri : ‖A (a • x + b • y)‖ ≤ a * ‖A x‖ + b * ‖A y‖ := by
      rw [map_add, map_smul, map_smul]
      calc ‖a • A x + b • A y‖ ≤ ‖a • A x‖ + ‖b • A y‖ := norm_add_le _ _
        _ = a * ‖A x‖ + b * ‖A y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    calc profile c ‖A (a • x + b • y)‖ ≤ profile c (a * ‖A x‖ + b * ‖A y‖) :=
          prof_mono hc (norm_nonneg _) htri
      _ ≤ a * profile c ‖A x‖ + b * profile c ‖A y‖ :=
          prof_convex hc (norm_nonneg _) (norm_nonneg _) ha hb hab
  · intro y
    set r := ‖A y‖ with hr_def
    set s := ‖y‖ with hs_def
    have hr : 0 ≤ r := norm_nonneg _
    have hs : 0 ≤ s := norm_nonneg _
    set t := 3 * c / (3 * c + 2 * r) with ht_def
    have hden : 0 < 3 * c + 2 * r := by positivity
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 := by
      rw [ht_def, div_le_one hden]; linarith
    have hconv : V (t • y) ≤ t * V y := by
      have := hV.2 (Set.mem_univ y) (Set.mem_univ 0) ht0.le (by linarith : (0:ℝ) ≤ 1 - t)
        (by ring)
      simpa [smul_zero, add_zero, hV0] using this
    have hl := hlow (t • y)
    rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht0.le] at hl
    have h1 : t * (t * r ^ 2 / 2 - t ^ 2 * s ^ 3 / 6) ≤ t * V y := by
      have : t * (t * r ^ 2 / 2 - t ^ 2 * s ^ 3 / 6)
          = (t * r) ^ 2 / 2 - (t * s) ^ 3 / 6 := by ring
      rw [this]; linarith
    have h2 : t * r ^ 2 / 2 - t ^ 2 * s ^ 3 / 6 ≤ V y := le_of_mul_le_mul_left h1 ht0
    have hs3 : s ^ 3 ≤ r ^ 3 / c := by
      rw [le_div_iff₀ hc]; linarith [hcube y]
    have h3 : t ^ 2 * s ^ 3 / 6 ≤ t ^ 2 * (r ^ 3 / c) / 6 := by gcongr
    have h4 := lower_alg hc hr
    rw [← ht_def] at h4
    linarith
