import OMAStatements.S_mo_84484
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_84484.main := by
  classical
  rintro ε hε ⟨A, ⟨P, hP⟩, hA⟩
  have hvol : (volume : Measure (ℝ × ℝ)) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hae : (fun x : ℝ × ℝ => if x ∈ P then (0 : ℝ) else 3 * ε) =ᵐ[volume.restrict
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)] fun _ => 3 * ε := by
    apply ae_restrict_of_ae
    have h0 : (volume : Measure (ℝ × ℝ)) (↑P : Set (ℝ × ℝ)) = 0 :=
      P.finite_toSet.measure_zero _
    have : ((↑P : Set (ℝ × ℝ))ᶜ) ∈ ae (volume : Measure (ℝ × ℝ)) := compl_mem_ae_iff.2 h0
    filter_upwards [this] with x hx
    have hx' : x ∉ P := by simpa using hx
    simp [hx']
  have hfin : (volume : Measure (ℝ × ℝ)) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) < ⊤ := by
    rw [hvol]; exact ENNReal.one_lt_top
  have hci : IntegrableOn (fun _ : ℝ × ℝ => 3 * ε) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    integrableOn_const hfin.ne
  have h1 := hA _ (hci.congr hae.symm)
  rw [integral_congr_ae hae, setIntegral_const, measureReal_def, hvol,
    hP _ (fun p hp => by simp [hp])] at h1
  have h2 := hA 0 (by
    have : IntegrableOn (fun _ : ℝ × ℝ => (0 : ℝ)) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      integrableOn_zero
    exact this)
  have h3 : (∫ x in (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1), (0 : ℝ × ℝ → ℝ) x) = 0 := by
    simp
  rw [h3] at h2
  simp at h1
  rw [abs_le] at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]
