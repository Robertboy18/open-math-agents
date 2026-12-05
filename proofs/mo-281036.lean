import OMAStatements.S_mo_281036

open OMA.S_mo_281036 in
theorem OMA.solution : type_of% @OMA.S_mo_281036.main := by
  intro s hs
  have key : Summable (fun k : ℤ × ℤ => term s k) := by
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = s.re := ⟨_, rfl⟩
    have hσ0 : 0 < σ := hσ ▸ hs
    have h1 : Summable (fun n : ℤ => Real.exp (-(σ/4) * |(n:ℝ)|)) := by
      have h0 := Real.summable_exp_nat_mul_iff.2 (show -(σ/4) < 0 by linarith)
      apply Summable.of_nat_of_neg
      · refine h0.congr fun n => ?_
        simp [mul_comm]
      · refine h0.congr fun n => ?_
        simp [mul_comm]
    have h2 := (h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le)
      (fun _ => (Real.exp_pos _).le)).mul_left (2/σ)
    refine Summable.of_norm_bounded h2 fun k => ?_
    have ht : 0 ≤ absK k := Real.sqrt_nonneg _
    have hn : ‖term s k‖ = |absK k / g k| * Real.exp (-σ * absK k) := by
      unfold term
      rw [norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_eq_abs]
      congr 2
      simp [hσ]
    have hd : |absK k / (g k : ℝ)| ≤ absK k := by
      rw [abs_of_nonneg (div_nonneg ht (Nat.cast_nonneg _))]
      rcases Nat.eq_zero_or_pos (g k) with h | h
      · rw [h]; simpa using ht
      · exact div_le_self ht (by exact_mod_cast h)
    have hlow : (|(k.1:ℝ)| + |(k.2:ℝ)|) / 2 ≤ absK k := by
      have e : (|(k.1:ℝ)| + |(k.2:ℝ)|) / 2 = Real.sqrt (((|(k.1:ℝ)| + |(k.2:ℝ)|) / 2)^2) := by
        rw [Real.sqrt_sq (by positivity)]
      rw [e]
      apply Real.sqrt_le_sqrt
      nlinarith [sq_abs (k.1:ℝ), sq_abs (k.2:ℝ), sq_nonneg (|(k.1:ℝ)| - |(k.2:ℝ)|)]
    have hx : absK k ≤ (2/σ) * Real.exp (σ * absK k / 2) := by
      have := Real.add_one_le_exp (σ * absK k / 2)
      have h3 : (2/σ) * (σ * absK k / 2 + 1) ≤ (2/σ) * Real.exp (σ * absK k / 2) :=
        mul_le_mul_of_nonneg_left this (by positivity)
      have h4 : (2/σ) * (σ * absK k / 2 + 1) = absK k + 2/σ := by field_simp
      have : 0 < 2/σ := by positivity
      linarith
    have he : Real.exp (-σ * absK k) = Real.exp (-(σ * absK k / 2)) * Real.exp (-(σ * absK k / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hc : Real.exp (σ * absK k / 2) * Real.exp (-(σ * absK k / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have hm : Real.exp (-(σ * absK k / 2)) ≤
        Real.exp (-(σ/4) * |(k.1:ℝ)|) * Real.exp (-(σ/4) * |(k.2:ℝ)|) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith
    rw [hn]
    calc |absK k / (g k : ℝ)| * Real.exp (-σ * absK k)
        ≤ absK k * Real.exp (-σ * absK k) :=
          mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le
      _ ≤ (2/σ) * Real.exp (σ * absK k / 2) * Real.exp (-σ * absK k) :=
          mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
      _ = (2/σ) * Real.exp (-(σ * absK k / 2)) := by
          rw [he, mul_assoc, ← mul_assoc (Real.exp (σ * absK k / 2)), hc, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  exact key.subtype _
