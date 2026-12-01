import OMAStatements.S_mo_114493

lemma OMA.mo114493_coord_lt {z : Fin 2 → ℂ} (hz : z ∈ Metric.ball (0 : Fin 2 → ℂ) 1) :
    ‖z 0‖ < 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact lt_of_le_of_lt (norm_le_pi_norm z 0) hz

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_114493.main) := by
  intro h
  obtain ⟨g, hg, hsum⟩ := h 2 le_rfl 1 (fun _ z => z 0 - 1)
    (fun _ => ⟨by fun_prop, ⟨2, fun z hz => by
      have h1 := OMA.mo114493_coord_lt hz
      calc ‖z 0 - 1‖ ≤ ‖z 0‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith⟩⟩)
    (fun z hz => ⟨0, by
      have h1 := OMA.mo114493_coord_lt hz
      intro h0
      have : z 0 = 1 := sub_eq_zero.mp h0
      rw [this, norm_one] at h1
      exact lt_irrefl _ h1⟩)
  obtain ⟨M, hM⟩ := (hg 0).2
  set e : ℝ := 1 / (|M| + 2) with he
  have hMpos : 0 < |M| + 2 := by positivity
  have he0 : 0 < e := by positivity
  have he1 : e < 1 := by
    rw [he, div_lt_one hMpos]; linarith [abs_nonneg M]
  set z : Fin 2 → ℂ := fun _ => ((1 - e : ℝ) : ℂ) with hz
  have hzb : z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff one_pos]
    intro i
    simp only [hz, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith)]
    linarith
  have hs := hsum z hzb
  rw [Fin.sum_univ_one] at hs
  have hn := congrArg norm hs
  rw [norm_mul, norm_one] at hn
  have hz0 : ‖z 0 - 1‖ = e := by
    simp only [hz]
    rw [show ((1 - e : ℝ) : ℂ) - 1 = ((-e : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_of_pos he0]
  rw [hz0] at hn
  have hg0 : ‖g 0 z‖ = |M| + 2 := by
    rw [he] at hn
    field_simp at hn
    linarith
  have := hM z hzb
  rw [hg0] at this
  linarith [le_abs_self M]
