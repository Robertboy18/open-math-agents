import OMAStatements.S_mo_318806

theorem OMA.solution : type_of% @OMA.S_mo_318806.main := by
  let P (s t : ℝ) (i j : Bool) : ℝ :=
    if s < 1 ∧ 1 ≤ t then 1 / 2 else if i = j then 1 else 0
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t h i j
    dsimp only [P]
    split_ifs <;> norm_num
  · intro s t h i
    by_cases hc : s < 1 ∧ 1 ≤ t <;> cases i <;>
      norm_num [P, Fintype.sum_bool, hc]
  · intro t i j
    have hn : ¬ (t < 1 ∧ 1 ≤ t) := fun h => (not_lt_of_ge h.2) h.1
    simp [P, hn]
  · intro s u t hsu hut i j
    by_cases hs : s < 1 <;> by_cases hu : u < 1 <;>
      by_cases hv : 1 ≤ u <;> by_cases ht : 1 ≤ t
    all_goals try (exfalso; linarith)
    all_goals cases i <;> cases j <;> norm_num [Fintype.sum_bool, P, hs, hu, hv, ht]
  · intro h
    have hc : ContinuousAt (fun t : ℝ => if 1 ≤ t then (1 / 2 : ℝ) else 0) 1 := by
      simpa [P] using h
    obtain ⟨δ, hpos, hδ⟩ := Metric.continuousAt_iff.mp hc (1 / 4) (by norm_num)
    have hx : ¬ (1 ≤ 1 - δ / 2) := by linarith
    have hd : dist (1 - δ / 2) 1 < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hh := hδ hd
    norm_num [Real.dist_eq, hx] at hh
