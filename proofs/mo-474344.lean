import OMAStatements.S_mo_474344

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_474344.main := by
  intro 𝕜 X _ _ _ _ _ _ A T hT f s t hs ht hint
  refine ⟨(T t).intervalIntegral_comp_comm hint, ?_⟩
  intro u hu
  obtain ⟨hIs, hus⟩ := hu s ⟨hs, by linarith⟩
  obtain ⟨hIts, huts⟩ := hu (t + s) ⟨by linarith, le_rfl⟩
  have hcongr : (∫ σ in 0..s, T t (T (s - σ) (f σ))) =
      ∫ σ in 0..s, T (t + s - σ) (f σ) := by
    apply intervalIntegral.integral_congr
    intro σ hσ
    rw [Set.uIcc_of_le hs] at hσ
    simp only
    rw [← hT.add_apply t (s - σ) ht (by linarith [hσ.2])]
    congr 2
    ring
  have h1 : IntervalIntegrable (fun σ => T (t + s - σ) (f σ)) volume 0 s :=
    hIts.mono_set (by
      rw [Set.uIcc_of_le hs, Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc le_rfl (by linarith))
  have h2 : IntervalIntegrable (fun σ => T (t + s - σ) (f σ)) volume s (t + s) :=
    hIts.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc hs le_rfl)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hshift : (∫ σ in 0..t, T (t - σ) (f (s + σ))) =
      ∫ σ in s..(t + s), T (t + s - σ) (f σ) := by
    have := intervalIntegral.integral_comp_add_left
      (fun σ => T (t + s - σ) (f σ)) (a := 0) (b := t) s
    simp only [add_zero] at this
    rw [show s + t = t + s by ring] at this
    rw [← this]
    apply intervalIntegral.integral_congr
    intro σ _
    simp only
    congr 2
    ring
  rw [huts, hus, map_add, ← hT.add_apply t s ht hs, ← (T t).intervalIntegral_comp_comm hIs,
    hcongr, hshift, add_assoc, hsplit]
