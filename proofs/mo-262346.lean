import OMAStatements.S_mo_262346

theorem mo262346_rank (p q : ℕ) (block : Fin p → Fin q) :
    ((1 : Matrix (Fin q) (Fin q) ℝ).submatrix block block).rank ≤ q := by
  have h : (1 : Matrix (Fin q) (Fin q) ℝ).submatrix block block
      = (1 : Matrix (Fin q) (Fin q) ℝ).submatrix block id *
        (1 : Matrix (Fin q) (Fin q) ℝ).submatrix id block := by
    rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.one_mul]
  rw [h]
  calc _ ≤ ((1 : Matrix (Fin q) (Fin q) ℝ).submatrix id block).rank :=
        Matrix.rank_mul_le_right _ _
    _ ≤ Fintype.card (Fin q) := Matrix.rank_le_card_height _
    _ = q := Fintype.card_fin q

theorem OMA.solution : type_of% @OMA.S_mo_262346.main := by
  intro p q block R
  refine ⟨Matrix.PosSemidef.one.submatrix block, mo262346_rank p q block, ?_, ?_⟩
  · intro i
    simp [R, Matrix.submatrix_apply]
  · intro i j hij
    simp [R, Matrix.submatrix_apply, hij]
