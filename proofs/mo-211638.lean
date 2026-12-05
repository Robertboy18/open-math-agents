import OMAStatements.S_mo_211638

open OMA.S_mo_211638 in
lemma OMA.S_mo_211638.quad_finite (p q : ℝ) : {t : ℝ | t ^ 2 = p * t + q}.Finite := by
  rcases Set.eq_empty_or_nonempty {t : ℝ | t ^ 2 = p * t + q} with h | ⟨a, ha⟩
  · rw [h]; exact Set.finite_empty
  · apply Set.Finite.subset (Set.toFinite {a, p - a})
    intro t ht
    simp only [Set.mem_setOf_eq] at ha ht
    have h : (t - a) * (t - (p - a)) = 0 := by linear_combination ht - ha
    rcases mul_eq_zero.1 h with h | h
    · left; linarith
    · right; simp only [Set.mem_singleton_iff]; linarith

open OMA.S_mo_211638 in
lemma OMA.S_mo_211638.pl_id : PLTranslation (fun t => t) := by
  intro R _
  refine ⟨{((1:ℝ), (1:ℝ), (0:ℝ))}, ?_⟩
  intro t _ x _
  refine ⟨_, Finset.mem_singleton_self _, ?_⟩
  simp only
  ring

open OMA.S_mo_211638 in
lemma OMA.S_mo_211638.not_pl_sq : ¬ PLTranslation (fun t => t ^ 2) := by
  intro h
  obtain ⟨s, hs⟩ := h 1 one_pos
  have hsub : Set.Icc (0:ℝ) 1 ⊆ ⋃ c ∈ s, {t : ℝ | t ^ 2 = c.1 * t + c.2.2} := by
    intro t ht
    obtain ⟨c, hc, hEq⟩ := hs t ht 0 ⟨by norm_num, by norm_num⟩
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨c, hc, by linarith⟩
  have hfin : (⋃ c ∈ s, {t : ℝ | t ^ 2 = c.1 * t + c.2.2}).Finite :=
    Set.Finite.biUnion s.finite_toSet (fun c _ => OMA.S_mo_211638.quad_finite c.1 c.2.2)
  exact Set.Icc_infinite (zero_lt_one' ℝ) (hfin.subset hsub)

open OMA.S_mo_211638 in
lemma OMA.S_mo_211638.sq_cont (T : TopologicalSpace ℝ)
    (h1 : @ContinuousOn ℝ ℝ usual T (fun t => t) (Set.Icc 0 1)) :
    @ContinuousOn ℝ ℝ usual T (fun t => t ^ 2) (Set.Icc 0 1) := by
  have hm : Set.MapsTo (fun t : ℝ => t ^ 2) (Set.Icc 0 1) (Set.Icc 0 1) := by
    intro t ht
    exact ⟨pow_nonneg ht.1 2, pow_le_one₀ ht.1 ht.2⟩
  intro t ht
  have h2 : Filter.Tendsto (fun t : ℝ => t ^ 2) (@nhdsWithin ℝ usual t (Set.Icc 0 1))
      (@nhdsWithin ℝ usual (t ^ 2) (Set.Icc 0 1)) :=
    @ContinuousWithinAt.tendsto_nhdsWithin ℝ ℝ usual usual _ _ _ _
      (@Continuous.continuousWithinAt ℝ ℝ usual usual _ _ _
        (@continuous_pow ℝ usual _ _ 2)) hm
  have h3 : Filter.Tendsto (fun t : ℝ => t) (@nhdsWithin ℝ usual (t ^ 2) (Set.Icc 0 1))
      (@nhds ℝ T (t ^ 2)) := h1 (t ^ 2) (hm ht)
  exact Filter.Tendsto.comp h3 h2

theorem OMA.solution : type_of% @OMA.S_mo_211638.main := by
  rintro ⟨T, hT⟩
  have h0 : @ContinuousOn ℝ ℝ OMA.S_mo_211638.usual OMA.S_mo_211638.usual
      (fun t => t) (Set.Icc 0 1) :=
    @Continuous.continuousOn ℝ ℝ OMA.S_mo_211638.usual OMA.S_mo_211638.usual _ _
      (@continuous_id' ℝ OMA.S_mo_211638.usual)
  have h1 : @ContinuousOn ℝ ℝ OMA.S_mo_211638.usual T (fun t => t) (Set.Icc 0 1) :=
    (hT (fun t => t) h0).2 OMA.S_mo_211638.pl_id
  have h2 : @ContinuousOn ℝ ℝ OMA.S_mo_211638.usual OMA.S_mo_211638.usual
      (fun t => t ^ 2) (Set.Icc 0 1) :=
    @Continuous.continuousOn ℝ ℝ OMA.S_mo_211638.usual OMA.S_mo_211638.usual _ _
      (@continuous_pow ℝ OMA.S_mo_211638.usual _ _ 2)
  exact OMA.S_mo_211638.not_pl_sq ((hT _ h2).1 (OMA.S_mo_211638.sq_cont T h1))
