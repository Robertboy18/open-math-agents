import OMAStatements.S_mo_159093

lemma registry_lip_dist (K : NNReal) (g : ℝ → ℝ) (s : Set ℝ) :
    LipschitzOnWith K g s ↔ ∀ x ∈ s, ∀ y ∈ s,
      dist (g x) (g y) ≤ (K : ℝ) * dist x y := by
  simp only [LipschitzOnWith, edist_nndist, dist_nndist,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_mul, NNReal.coe_le_coe]

theorem OMA.solution : type_of% @OMA.S_mo_159093.main := by
  intro K fs f hfs hlim
  constructor
  · apply (registry_lip_dist ..).2
    intro x hx y hy
    by_contra! h
    let e := (dist (f x) (f y) - (K : ℝ) * dist x y) / 2
    have he : 0 < e := half_pos (sub_pos.mpr h)
    have ex := Metric.tendsto_nhds.mp (hlim x hx) e he
    have ey := Metric.tendsto_nhds.mp (hlim y hy) e he
    obtain ⟨n, hnx, hny⟩ := (ex.and ey).exists
    have hbound := (registry_lip_dist ..).1 (hfs n).1 x hx y hy
    have ht := dist_triangle4 (f x) (fs n x) (fs n y) (f y)
    rw [dist_comm (f x) (fs n x)] at ht
    change dist (fs n x) (f x) < e at hnx
    change dist (fs n y) (f y) < e at hny
    dsimp [e] at hnx hny
    linarith
  · have hz : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    by_contra h
    have he : 0 < dist (0 : ℝ) (f 0) := by
      rw [Real.dist_eq]
      exact abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h))
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp (hlim 0 hz) _ he).exists
    change dist (fs n 0) (f 0) < dist 0 (f 0) at hn
    rw [(hfs n).2] at hn
    exact lt_irrefl _ hn
