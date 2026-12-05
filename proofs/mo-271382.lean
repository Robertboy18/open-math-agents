import OMAStatements.S_mo_271382

theorem OMA.solution : type_of% @OMA.S_mo_271382.main := by
  intro m n h y
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (I := OMA.S_mo_271382.reln (m + 2)) y.val
  refine ⟨⟨Ideal.Quotient.mk (OMA.S_mo_271382.reln n) z, ?_⟩, ?_⟩
  · have hy : OMA.S_mo_271382.trunc (Nat.le_add_right m 2) y.val = 0 := y.property
    rw [← hz] at hy
    change Ideal.Quotient.mk (OMA.S_mo_271382.reln m) z = 0 at hy
    change Ideal.Quotient.mk (OMA.S_mo_271382.reln m) z = 0
    exact hy
  · apply Subtype.ext
    change Ideal.Quotient.mk (OMA.S_mo_271382.reln (m + 2)) z = y.val
    exact hz
