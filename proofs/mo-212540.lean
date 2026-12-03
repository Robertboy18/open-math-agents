import OMAStatements.S_mo_212540

theorem OMA.solution : type_of% @OMA.S_mo_212540.main := by
  intro w c hw hz hpos
  have hmem : ∀ t, 0 < t → w t = 0 →
      t ∈ {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0 : ℝ) t)} := by
    intro t ht hwt
    refine ⟨ht, ?_⟩
    rw [hwt, abs_zero, mul_zero]
    obtain ⟨s, hs, hws⟩ := hpos t ht
    have hb : BddAbove (w '' Set.Icc (0:ℝ) t) := (isCompact_Icc.image hw).bddAbove
    exact lt_of_lt_of_le hws (le_csSup hb ⟨s, hs, rfl⟩)
  have hbdd : BddBelow {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0 : ℝ) t)} :=
    ⟨0, fun t ht => le_of_lt ht.1⟩
  obtain ⟨t1, ht1, -, hw1⟩ := hz 1 one_pos
  apply le_antisymm
  · apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨t, ht, htε, hwt⟩ := hz ε hε
    calc sInf {t : ℝ | 0 < t ∧ c * |w t| < sSup (w '' Set.Icc (0 : ℝ) t)} ≤ t :=
          csInf_le hbdd (hmem t ht hwt)
      _ < ε := htε
      _ = 0 + ε := (zero_add ε).symm
  · exact le_csInf ⟨t1, hmem t1 ht1 hw1⟩ (fun t ht => le_of_lt ht.1)
