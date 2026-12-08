import OMAStatements.S_mo_33666

open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_33666.main := by
  intro K _ _ _ n U V W _ _ _
  let G := Matrix.GeneralLinearGroup (Fin n) K
  letI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0))
  simpa only [FDRep.char_tensor, Pi.mul_apply, Nat.card_eq_fintype_card] using
    (FDRep.scalar_product_char_eq_finrank_equivariant U (V ⊗ W)).symm
