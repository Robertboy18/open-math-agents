import OMAStatements.S_arxiv_2102_09040

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_09040.main := by
  intro γ z hz h01
  have hl := (AddCircle.isCoveringMap_coe (2 * Real.pi : ℝ)).liftPath_lifts
    (OMA.S_arxiv_2102_09040.direction γ z hz) (γ 0 - z).arg rfl
  have h1 : ((OMA.S_arxiv_2102_09040.liftedAngle γ z hz 1 : ℝ) : Real.Angle)
      = OMA.S_arxiv_2102_09040.direction γ z hz 1 := congr_fun hl 1
  have h0 : ((OMA.S_arxiv_2102_09040.liftedAngle γ z hz 0 : ℝ) : Real.Angle)
      = OMA.S_arxiv_2102_09040.direction γ z hz 0 := congr_fun hl 0
  have hd : OMA.S_arxiv_2102_09040.direction γ z hz 1
      = OMA.S_arxiv_2102_09040.direction γ z hz 0 := by
    change (((γ 1 - z).arg : ℝ) : Real.Angle) = (((γ 0 - z).arg : ℝ) : Real.Angle)
    rw [h01]
  exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (h1.trans (hd.trans h0.symm))
