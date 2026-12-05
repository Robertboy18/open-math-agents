import OMAStatements.S_mo_277318

theorem OMA.solution : type_of% @OMA.S_mo_277318.main := by
  intro V E _ _ _ s t
  have h : Matrix.mulVecLin (Matrix.of (fun (e : E) (v : V) =>
      (if t e = v then (1 : ℚ) else 0) - (if s e = v then 1 else 0))) = OMA.S_mo_277318.cob s t := by
    apply LinearMap.ext
    intro f
    funext e
    simp [OMA.S_mo_277318.cob, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  have hr : Matrix.rank (fun (e : E) (v : V) =>
      (if t e = v then (1 : ℚ) else 0) - (if s e = v then 1 else 0))
      = Module.finrank ℚ (LinearMap.range (OMA.S_mo_277318.cob s t)) := by
    rw [← h]
    rfl
  rw [hr]
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range (OMA.S_mo_277318.cob s t))
  rw [Module.finrank_fintype_fun_eq_card] at h1
  omega
