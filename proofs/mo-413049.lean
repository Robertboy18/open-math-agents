import OMAStatements.S_mo_413049

open Set OMA.S_mo_413049

theorem OMA.solution : type_of% @OMA.S_mo_413049.main := by
  intro G D f g hG hD hc hsub hf hg hbd
  let S : Set ℝ := modulusGap f g '' frontier D
  have hpos : ∀ a ∈ S, 0 < a := by
    rintro a ⟨z, hz, rfl⟩
    exact sub_pos.mpr (hbd z hz)
  have hlower : 0 ∈ lowerBounds S := fun a ha => (hpos a ha).le
  have hm : 0 ≤ sInf S := by
    rcases S.eq_empty_or_nonempty with h | h
    · rw [h, Real.sInf_empty]
    · exact le_csInf h hlower
  have hcont : ContinuousOn (modulusGap f g) (closure D) :=
    ((hf.continuousOn.mono hsub).norm).sub ((hg.continuousOn.mono hsub).norm)
  constructor
  · apply hc.of_isClosed_subset
    · exact hcont.preimage_isClosed_of_isClosed isClosed_closure
        (isClosed_Iic (a := sInf S / 2))
    · exact fun z hz => hz.1
  constructor
  · intro z hz
    by_contra hn
    have hfr : z ∈ frontier D := by
      rw [frontier, hD.interior_eq]
      exact ⟨hz.1, hn⟩
    have ha : modulusGap f g z ∈ S := ⟨z, hfr, rfl⟩
    have hle : sInf S ≤ modulusGap f g z := csInf_le ⟨0, hlower⟩ ha
    have hp := hpos _ ha
    have hzle : modulusGap f g z ≤ sInf S / 2 := hz.2
    linarith
  · intro z hz he
    refine ⟨subset_closure hz, ?_⟩
    have heq : f z = -g z := by linear_combination he
    change modulusGap f g z ≤ sInf S / 2
    rw [modulusGap, heq, norm_neg, sub_self]
    linarith
