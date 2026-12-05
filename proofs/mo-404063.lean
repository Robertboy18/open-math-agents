import OMAStatements.S_mo_404063

open OMA.S_mo_404063

lemma mo404063_boundary_even (X : Sym2) : boundary X ∈ AddSubgroup.zmultiples (2 : ℤ) := by
  have hs : X.val 1 0 = X.val 0 1 := congrFun (congrFun X.property 0) 1
  change ∃ k : ℤ, k • (2 : ℤ) = boundary X
  refine ⟨-X.val 0 1, ?_⟩
  simp [boundary, face, Fin.sum_univ_two, hs]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_404063.main := by
  rintro ⟨e⟩
  have hle : AddSubgroup.closure (Set.range boundary) ≤ AddSubgroup.zmultiples (2 : ℤ) := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨X, rfl⟩
    exact mo404063_boundary_even X
  have hzero : (QuotientAddGroup.mk (1 : ℤ) : H1) = 0 :=
    e.injective (Subsingleton.elim _ _)
  have hmem : (1 : ℤ) ∈ AddSubgroup.closure (Set.range boundary) :=
    (QuotientAddGroup.eq_zero_iff (1 : ℤ)).mp hzero
  have h := hle hmem
  change ∃ k : ℤ, k • (2 : ℤ) = 1 at h
  obtain ⟨k, hk⟩ := h
  simp only [zsmul_eq_mul] at hk
  omega
