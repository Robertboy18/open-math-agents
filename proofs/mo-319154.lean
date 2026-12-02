import OMAStatements.S_mo_319154

theorem OMA.solution : type_of% @OMA.S_mo_319154.main := by
  intro C A B hC hA hB
  have hCA : 0 ≤ C * A := mul_nonneg hC hA.le
  have hD : 0 < C * A + B := by linarith
  refine ⟨B / (C * A + B), div_pos hB hD, ?_⟩
  have he : 0 < B / (C * A + B) := div_pos hB hD
  have hmul : B / (C * A + B) * (C * A + B) = B := div_mul_cancel₀ B hD.ne'
  generalize B / (C * A + B) = e at he hmul
  have hk : C * A * e = B - B * e := by
    have : e * (C * A + B) = e * (C * A) + e * B := by ring
    linarith
  have h1 : C * A * e ^ 4 = e ^ 3 * (B - B * e) := by
    rw [← hk]; ring
  rw [h1]
  have h2 : B * e ^ 2 - e ^ 3 * (B - B * e) = B * e ^ 2 * ((e - 1 / 2) ^ 2 + 3 / 4) := by ring
  have h3 : 0 < B * e ^ 2 * ((e - 1 / 2) ^ 2 + 3 / 4) := by positivity
  linarith
