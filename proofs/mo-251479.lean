import OMAStatements.S_mo_251479

theorem OMA.solution : type_of% @OMA.S_mo_251479.main := by
  intro n E _ _ T p U V C K hU hV hC hK hTUV _ hTd hTb hpd hpb x δ hx hxδ
  have h1 : ‖T (x + δ) - T x‖ ≤ C * ‖(x + δ) - x‖ :=
    hU.norm_image_sub_le_of_norm_fderiv_le hTd hTb hx hxδ
  have h2 : ‖p (T (x + δ)) - p (T x)‖ ≤ K * ‖T (x + δ) - T x‖ :=
    hV.norm_image_sub_le_of_norm_fderiv_le hpd hpb (hTUV hx) (hTUV hxδ)
  rw [add_sub_cancel_left] at h1
  calc ‖p (T (x + δ)) - p (T x)‖ ≤ K * ‖T (x + δ) - T x‖ := h2
    _ ≤ K * (C * ‖δ‖) := mul_le_mul_of_nonneg_left h1 hK
    _ = K * C * ‖δ‖ := by ring
