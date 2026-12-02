import OMAStatements.S_mo_247468

theorem OMA.solution : type_of% @OMA.S_mo_247468.main := by
  intro s μ hs hμ hμ1
  constructor
  · rw [div_mul_cancel₀ _ (ne_of_gt hs)]
    apply abs_le.mpr
    constructor <;> linarith
  · intro w hw
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hμ1) hs.le)]
    apply le_trans _ (le_abs_self w)
    apply (div_le_iff₀ hs).mpr
    linarith [(abs_le.mp hw).1]
