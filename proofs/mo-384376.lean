import OMAStatements.S_mo_384376

theorem OMA.solution : type_of% @OMA.S_mo_384376.main := by
  refine ⟨⟨((Real.expOrderIso).toHomeomorph.symm).prodCongr (Homeomorph.refl ℝ)⟩,
    fun r => r⁻¹, ?_, ?_, ?_⟩
  · exact (contDiffOn_inv ℝ).mono (fun x hx => ne_of_gt hx)
  · intro r hr
    exact inv_pos.2 hr
  · intro δ hδ B hB
    have hB1 : (0 : ℝ) < B + 1 := by linarith
    have hr : (0 : ℝ) < min (δ / 2) (1 / (B + 1)) := lt_min (by linarith) (by positivity)
    have hle : min (δ / 2) (1 / (B + 1)) ≤ 1 / (B + 1) := min_le_right _ _
    have hlt : min (δ / 2) (1 / (B + 1)) < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    generalize min (δ / 2) (1 / (B + 1)) = r at hr hle hlt
    refine ⟨r, ⟨hr, hlt⟩, ?_⟩
    have hd : deriv (deriv fun x : ℝ => x⁻¹) r = 2 / r ^ 3 := by
      rw [deriv_inv']
      have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2)⁻¹)
          (-(-(((2 : ℕ) : ℝ) * r ^ (2 - 1)) / (r ^ 2) ^ 2)) r :=
        ((hasDerivAt_pow 2 r).inv (by positivity)).neg
      rw [h1.deriv]
      push_cast
      field_simp
    rw [hd]
    have e : -(2 / r ^ 3) / r⁻¹ = -(2 / r ^ 2) := by field_simp
    rw [e, neg_lt_neg_iff, lt_div_iff₀ (by positivity)]
    have h1 : r * (B + 1) ≤ 1 := by
      rw [le_div_iff₀ hB1] at hle
      exact hle
    have h2 : (r * (B + 1)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h1
    have h3 : 0 ≤ r ^ 2 * B ^ 2 := by positivity
    have h4 : 0 ≤ r ^ 2 * B := by positivity
    nlinarith [sq_nonneg r]
