import OMAStatements.S_mo_197787

lemma OMA.mo197787_le_ker :
    OMA.S_mo_197787.boundaries (-2) ≤
      LinearMap.ker (Finsupp.lapply (R := ℂ) (M := ℂ) (-1 : ℤ)) := by
  unfold OMA.S_mo_197787.boundaries
  rw [Submodule.span_le]
  rintro x (⟨n, rfl⟩ | ⟨n, rfl⟩)
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.lapply_apply]
    rw [Finsupp.single_apply, if_neg (by omega)]
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.lapply_apply]
    rw [Finsupp.single_apply, if_neg (by omega)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_197787.main) := by
  intro h
  have hs := h 3 4 (by norm_num) (by norm_num)
  have h2 : ((4 : ℕ) : ℤ) - 2 * ((3 : ℕ) : ℤ) = -2 := by norm_num
  rw [h2] at hs
  have hmem : (Finsupp.single (-1 : ℤ) (1 : ℂ)) ∈ OMA.S_mo_197787.boundaries (-2) :=
    (Submodule.Quotient.mk_eq_zero _).1 (Subsingleton.elim _ _)
  have hk := OMA.mo197787_le_ker hmem
  rw [LinearMap.mem_ker, Finsupp.lapply_apply, Finsupp.single_eq_same] at hk
  exact one_ne_zero hk
