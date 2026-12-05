import OMAStatements.S_mo_190710

theorem OMA.solution : type_of% @OMA.S_mo_190710.main := by
  constructor
  · intro R _ A J K B hA hB
    refine ⟨sup_le hA Ideal.mul_le_left, ?_⟩
    intro x hx
    apply Submodule.mem_colon.mpr
    intro y hy
    exact hB (Ideal.mul_mem_mul hx hy)
  · intro R _ n M
    dsimp only
    intro r
    constructor
    · intro hr
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hr
      refine ⟨a • M.adjugate, ?_⟩
      rw [Matrix.mul_smul, Matrix.mul_adjugate, ← mul_smul, ha]
    · rintro ⟨C, hC⟩
      apply Ideal.mem_span_singleton'.mpr
      refine ⟨C.det, ?_⟩
      rw [mul_comm]
      simpa only [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
        mul_one] using congrArg Matrix.det hC
