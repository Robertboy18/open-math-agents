import OMAStatements.S_mo_177630

theorem OMA.solution : type_of% @OMA.S_mo_177630.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    apply Subtype.ext
    apply ZFSet.ext
    intro w
    simp only [OMA.S_mo_177630.adj, ZFSet.mem_insert_iff]
    tauto
  · intro x y z
    apply Subtype.ext
    apply ZFSet.ext
    intro w
    simp only [OMA.S_mo_177630.adj, ZFSet.mem_insert_iff]
    tauto
  · intro x y z h
    have h1 := congrArg Subtype.val h
    simp only [OMA.S_mo_177630.adj] at h1
    have hz : z.val ∈ insert y.val x.val := by
      rw [← h1]
      exact ZFSet.mem_insert _ _
    rcases ZFSet.mem_insert_iff.1 hz with h2 | h2
    · exact Or.inr (Subtype.ext h2)
    · left
      apply Subtype.ext
      apply ZFSet.ext
      intro w
      simp only [OMA.S_mo_177630.adj, ZFSet.mem_insert_iff]
      constructor
      · rintro (rfl | hw)
        · exact h2
        · exact hw
      · intro hw
        exact Or.inr hw
  · intro x h
    have h1 := congrArg Subtype.val h
    simp only [OMA.S_mo_177630.adj, OMA.S_mo_177630.zero] at h1
    have hx : x.val ∈ insert x.val ∅ := ZFSet.mem_insert _ _
    rw [h1] at hx
    exact ZFSet.mem_irrefl _ hx
