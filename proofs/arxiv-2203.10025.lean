import OMAStatements.S_arxiv_2203_10025

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_10025.main := by
  intro k u a hk hu ha
  let A := 1 + a * u
  let B := 1 + (1 + u) * a
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hc : 0 < 1 + a := by positivity
  have hBA : 1 ≤ B / A := by
    apply (le_div_iff₀ hA).2
    dsimp [A, B]
    nlinarith
  have hBA' : B / A ≤ 1 + a := by
    apply (div_le_iff₀ hA).2
    dsimp [A, B]
    nlinarith [mul_nonneg (sq_nonneg a) hu]
  have hl : 1 / (1 + a) ≤ (1 + u) / B := by
    apply (div_le_div_iff₀ hc hB).2
    dsimp [B]
    nlinarith
  have hr : (1 + u) / B ≤ 1 / a := by
    apply (div_le_div_iff₀ hB ha).2
    dsimp [B]
    nlinarith
  have heq : (1 + u) / A ^ k * B ^ (k - 1) = (1 + u) / B * (B / A) ^ k := by
    rw [Real.rpow_sub hB, Real.rpow_one, Real.div_rpow hB.le hA.le]
    ring
  change 1 / (1 + a) ≤ (1 + u) / A ^ k * B ^ (k - 1) ∧
    (1 + u) / A ^ k * B ^ (k - 1) ≤ (1 + a) ^ k / a
  rw [heq]
  constructor
  · calc
      1 / (1 + a) ≤ (1 + u) / B := hl
      _ = (1 + u) / B * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_rpow hBA hk) (by positivity)
  · calc
      (1 + u) / B * (B / A) ^ k ≤ (1 / a) * (1 + a) ^ k :=
        mul_le_mul hr (Real.rpow_le_rpow (by positivity) hBA' hk) (by positivity) (by positivity)
      _ = _ := by ring
