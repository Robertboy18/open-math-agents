import OMAStatements.S_mo_306278

open scoped Topology

lemma mo306278_seq_fst (a : ℝ) (k : ℤ) :
    Real.cos (2 * Real.pi * (a - (k : ℝ))) = Real.cos (2 * Real.pi * a) ∧
    Real.sin (2 * Real.pi * (a - (k : ℝ))) = Real.sin (2 * Real.pi * a) := by
  have h : 2 * Real.pi * (a - (k : ℝ)) = 2 * Real.pi * a - (k : ℝ) * (2 * Real.pi) := by ring
  rw [h, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
  exact ⟨rfl, rfl⟩

lemma mo306278_seq_snd (b : ℝ) (n : ℕ) :
    Real.cos (2 * Real.pi * (b + (n : ℝ))) = Real.cos (2 * Real.pi * b) ∧
    Real.sin (2 * Real.pi * (b + (n : ℝ))) = Real.sin (2 * Real.pi * b) := by
  have h : 2 * Real.pi * (b + (n : ℝ)) = 2 * Real.pi * b + (n : ℝ) * (2 * Real.pi) := by ring
  rw [h, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  exact ⟨rfl, rfl⟩

lemma mo306278_cos_arccos_div (c : ℝ) (h1 : -1 ≤ c) (h2 : c ≤ 1) :
    Real.cos (2 * Real.pi * (Real.arccos c / (2 * Real.pi))) = c := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hpi, Real.cos_arccos h1 h2]

theorem OMA.solution : type_of% @OMA.S_mo_306278.main := by
  intro hPS
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hs2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  set c1 : ℝ := -1 / (2 * Real.pi) with hc1
  set c2 : ℝ := -Real.sqrt 2 / (2 * Real.pi) with hc2
  have hc1a : -1 ≤ c1 := by
    rw [hc1, le_div_iff₀ hpi]; nlinarith
  have hc1b : c1 ≤ 1 := by
    rw [hc1, div_le_iff₀ hpi]; nlinarith
  have hc2a : -1 ≤ c2 := by
    rw [hc2, le_div_iff₀ hpi]; nlinarith
  have hc2b : c2 ≤ 1 := by
    rw [hc2, div_le_iff₀ hpi]; nlinarith
  set a : ℝ := Real.arccos c1 / (2 * Real.pi) with ha
  set b : ℝ := Real.arccos c2 / (2 * Real.pi) with hb
  have hca : Real.cos (2 * Real.pi * a) = c1 := mo306278_cos_arccos_div c1 hc1a hc1b
  have hcb : Real.cos (2 * Real.pi * b) = c2 := mo306278_cos_arccos_div c2 hc2a hc2b
  let x : ℕ → ℝ × ℝ := fun n => (a - ((⌊Real.sqrt 2 * (n : ℝ)⌋ : ℤ) : ℝ), b + (n : ℝ))
  have hgrad : ∀ n, OMA.S_mo_306278.gradF (x n) = 0 := by
    intro n
    simp only [OMA.S_mo_306278.gradF, x]
    rw [(mo306278_seq_fst a _).1, (mo306278_seq_snd b n).1, hca, hcb, hc1, hc2]
    have hpi' : (2 * Real.pi) ≠ 0 := ne_of_gt hpi
    ext
    · simp only [Prod.fst_zero]; field_simp; ring
    · simp only [Prod.snd_zero]; field_simp; ring
  have hF : ∀ n, OMA.S_mo_306278.F (x n) = OMA.S_mo_306278.F (a, b) +
      (Real.sqrt 2 * (n : ℝ) - ((⌊Real.sqrt 2 * (n : ℝ)⌋ : ℤ) : ℝ)) := by
    intro n
    simp only [OMA.S_mo_306278.F, x]
    rw [(mo306278_seq_fst a _).2, (mo306278_seq_snd b n).2]
    ring
  obtain ⟨φ, hφ, y, hy⟩ := hPS x ⟨|OMA.S_mo_306278.F (a, b)| + 1, by
    intro n
    rw [hF n]
    have h1 := Int.floor_le (Real.sqrt 2 * (n : ℝ))
    have h2 := Int.lt_floor_add_one (Real.sqrt 2 * (n : ℝ))
    refine (abs_add_le _ _).trans ?_
    have : |Real.sqrt 2 * (n : ℝ) - ((⌊Real.sqrt 2 * (n : ℝ)⌋ : ℤ) : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    linarith⟩ (by
      have : (fun n : ℕ => OMA.S_mo_306278.gradF (x n)) = fun _ => 0 := funext hgrad
      rw [this]; exact tendsto_const_nhds)
  have h2 : Filter.Tendsto (fun n : ℕ => (x (φ n)).2) Filter.atTop (𝓝 y.2) :=
    (continuous_snd.tendsto y).comp hy
  have h3 : Filter.Tendsto (fun n : ℕ => (x (φ n)).2) Filter.atTop Filter.atTop := by
    simp only [x]
    have hφt : Filter.Tendsto (fun n : ℕ => ((φ n : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
    exact Filter.tendsto_atTop_add_const_left _ b hφt
  exact not_tendsto_nhds_of_tendsto_atTop h3 _ h2
