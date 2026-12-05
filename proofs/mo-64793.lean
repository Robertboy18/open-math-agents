import OMAStatements.S_mo_64793

open OMA.S_mo_64793 in
lemma mo64793_closed : IsClosed X := by
  unfold X
  apply IsClosed.inter
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_eq (by fun_prop) (by fun_prop)

open OMA.S_mo_64793 in
lemma mo64793_sub : X ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
  rintro ⟨x, y, w, z⟩ ⟨_, h⟩
  simp only at h
  have hx : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg w, sq_nonneg z]
  have hy : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg w, sq_nonneg z]
  have hw : w ^ 2 ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg x, sq_nonneg z]
  have hz : z ^ 2 ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg w, sq_nonneg x]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Set.mem_Icc] <;> constructor <;> nlinarith

open OMA.S_mo_64793 in
lemma mo64793_crit : CriticalValues = Set.Icc (-1 : ℝ) 1 := by
  ext r
  constructor
  · rintro ⟨⟨x, y, w, z⟩, ⟨h1, h2⟩, hz, h3, h4, h5⟩
    simp only at h1 h2 hz h3 h4 h5
    subst hz
    have hz2 : z ^ 2 ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg w, sq_nonneg x]
    simp only [Set.mem_Icc]
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    have hnn : 0 ≤ 1 - r ^ 2 := by nlinarith
    refine ⟨(0, 0, Real.sqrt (1 - r ^ 2), r), ⟨?_, ?_⟩, rfl, ?_, ?_, ?_⟩
    · simp
    · simp only
      rw [Real.sq_sqrt hnn]; ring
    · simp
    · simp
    · simp

theorem OMA.solution : type_of% @OMA.S_mo_64793.main := by
  refine ⟨?_, mo64793_crit, ?_⟩
  · exact IsCompact.of_isClosed_subset
      (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
      mo64793_closed mo64793_sub
  · rw [mo64793_crit]
    exact Set.Icc_infinite (by norm_num)
