import OMAStatements.S_mo_231932

open OMA.S_mo_231932

theorem OMA.solution : type_of% @OMA.S_mo_231932.main := by
  intro p hp hp1
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  constructor
  · intro x hx hx1
    by_cases h : x < p
    · simp only [enc, if_pos h]
      change 0 ≤ x / p ∧ x / p < 1 ∧ p * (x / p) = x
      refine ⟨div_nonneg hx hp.le, (div_lt_one hp).2 h, ?_⟩
      field_simp [ne_of_gt hp] <;> ring
    · simp only [enc, if_neg h]
      change 0 ≤ (x - p) / (1 - p) ∧ (x - p) / (1 - p) < 1 ∧
        p + (1 - p) * ((x - p) / (1 - p)) = x
      refine ⟨div_nonneg (sub_nonneg.mpr (le_of_not_gt h)) hq.le,
        (div_lt_one hq).2 (by linarith), ?_⟩
      field_simp [ne_of_gt hq] <;> ring
  · intro b u hu hu1
    cases b
    · change 0 ≤ p + (1 - p) * u ∧ p + (1 - p) * u < 1 ∧
        enc p (p + (1 - p) * u) = (false, u)
      have hn := mul_nonneg hq.le hu
      have h : ¬ p + (1 - p) * u < p := by linarith
      have hl := mul_lt_mul_of_pos_left hu1 hq
      have he : (p + (1 - p) * u - p) / (1 - p) = u := by
        field_simp [ne_of_gt hq] <;> ring
      refine ⟨add_nonneg hp.le hn, by linarith, ?_⟩
      simp only [enc, if_neg h, he]
    · change 0 ≤ p * u ∧ p * u < 1 ∧ enc p (p * u) = (true, u)
      have h : p * u < p := by
        simpa using mul_lt_mul_of_pos_left hu1 hp
      have he : p * u / p = u := by
        field_simp [ne_of_gt hp] <;> ring
      refine ⟨mul_nonneg hp.le hu, h.trans hp1, ?_⟩
      simp only [enc, if_pos h, he]
