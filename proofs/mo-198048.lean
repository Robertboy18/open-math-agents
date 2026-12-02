import OMAStatements.S_mo_198048

open OMA.S_mo_198048 MeasureTheory Metric Polynomial
open scoped Pointwise

namespace DiskExample

abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev D (r : ℝ) : Set E := closedBall 0 r

lemma unit_pos : 0 < vol (D 1) := by
  exact ENNReal.toReal_pos (measure_closedBall_pos volume (0 : E) zero_lt_one).ne'
    measure_closedBall_lt_top.ne

lemma area {r : ℝ} (hr : 0 ≤ r) : vol (D r) = vol (D 1) * r ^ 2 := by
  unfold vol D
  rw [Measure.addHaar_closedBall' volume _ hr, ENNReal.toReal_mul,
    finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (sq_nonneg r), mul_comm]

lemma body {r : ℝ} (hr : 0 < r) : IsConvexBody (D r) := by
  refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, ?_⟩
  unfold D
  rw [interior_closedBall _ hr.ne']
  exact ⟨0, mem_ball_self hr⟩

lemma width {r : ℝ} (hr : 0 ≤ r) : W 1 (D r) = vol (D 1) * r := by
  classical
  let p : Polynomial ℝ := C (vol (D 1)) * (X + C r) ^ 2
  have hp : IsSteinerPolynomial (D r) p := by
    intro t ht
    change vol (closedBall (0 : E) r + t • closedBall (0 : E) 1) = p.eval t
    rw [smul_unitClosedBall_of_nonneg ht, closedBall_add_closedBall hr ht, zero_add]
    rw [area (add_nonneg hr ht)]
    simp [p, add_comm]
  have hex : ∃ q, IsSteinerPolynomial (D r) q := ⟨p, hp⟩
  have heq : Classical.choose hex = p := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ici_infinite (0 : ℝ)).mono
    intro t ht
    exact ((Classical.choose_spec hex) t ht).symm.trans (hp t ht)
  unfold W
  rw [dif_pos hex, heq]
  dsimp only [p]
  rw [coeff_C_mul, coeff_X_add_C_pow]
  norm_num [Nat.choose] <;> ring

end DiskExample

open DiskExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198048.main) := by
  intro H
  obtain ⟨f, hpos, hb⟩ := H 2 1 (by decide)
  let c := vol (D 1)
  have hc : 0 < c := unit_pos
  have hf := hpos c hc
  let R := 2 + c / f c
  have hR : 1 < R := by
    dsimp only [R]
    linarith [div_pos hc hf]
  have hR0 : 0 < R := by linarith
  have hi : 0 < R⁻¹ := inv_pos.mpr hR0
  have hi' : R⁻¹ < 1 := (inv_lt_one₀ hR0).mpr hR
  let a := (R - R⁻¹) / 2
  let b := (R + R⁻¹) / 2
  have ha : 0 < a := by dsimp only [a]; linarith
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hbp := ha.trans_le hab
  have hgap : vol (D b) - vol (D a) = c := by
    rw [area hbp.le, area ha.le]
    change c * ((R + R⁻¹) / 2) ^ 2 - c * ((R - R⁻¹) / 2) ^ 2 = c
    calc
      _ = c * (R * R⁻¹) := by ring
      _ = c := by rw [mul_inv_cancel₀ hR0.ne', mul_one]
  have hinc : vol (D a) < vol (D b) := by linarith
  have h := hb (D a) (D b) (body ha) (body hbp) (closedBall_subset_closedBall hab) hinc
  rw [hgap, width hbp.le, width ha.le] at h
  have hle : f c ≤ c / R := by
    calc
      f c ≤ c * b - c * a := h
      _ = c / R := by dsimp only [a, b]; rw [div_eq_mul_inv c R]; ring
  have hm := (le_div_iff₀ hR0).mp hle
  dsimp only [R] at hm
  nlinarith [div_mul_cancel₀ c hf.ne']
