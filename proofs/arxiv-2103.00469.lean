import OMAStatements.S_arxiv_2103_00469

open MeasureTheory

lemma OMA.mix_formula {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) (m : M) (κ : ℝ) (h0 : 0 < κ) (h1 : κ < 1)
    (hint : ∀ p : M, Integrable (fun x : M ↦ dist x p ^ 2) μ) (p : M) :
    OMA.S_arxiv_2103_00469.frechet (OMA.S_arxiv_2103_00469.mixAt μ m κ) p =
      κ * dist p m ^ 2 + (1 - κ) * OMA.S_arxiv_2103_00469.frechet μ p := by
  unfold OMA.S_arxiv_2103_00469.frechet OMA.S_arxiv_2103_00469.mixAt
  have hc : Continuous (fun x : M ↦ dist x p ^ 2) := by fun_prop
  have hd : Integrable (fun x : M ↦ dist x p ^ 2) (ENNReal.ofReal κ • Measure.dirac m) := by
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    exact integrable_dirac enorm_lt_top
  have hm : Integrable (fun x : M ↦ dist x p ^ 2) (ENNReal.ofReal (1 - κ) • μ) :=
    (hint p).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hd hm, integral_smul_measure, integral_smul_measure,
    integral_dirac' _ _ hc.stronglyMeasurable, ENNReal.toReal_ofReal h0.le,
    ENNReal.toReal_ofReal (by linarith), dist_comm m p]
  simp [smul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00469.main := by
  intro M _ _ _ μ _ m κ h0 h1 hint huniq
  have hf := OMA.mix_formula μ m κ h0 h1 hint
  refine ⟨hf, ?_, ?_⟩
  · intro p hp
    rw [hf, hf, dist_self]
    have hpos : 0 < dist p m := dist_pos.mpr hp
    have := huniq p hp
    have h2 : 0 < 1 - κ := by linarith
    nlinarith [mul_lt_mul_of_pos_left this h2, pow_pos hpos 2, mul_pos h0 (pow_pos hpos 2)]
  · rw [hf, dist_self]; ring
