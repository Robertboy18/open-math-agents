import OMAStatements.S_mo_291727

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_291727.main := by
  intro P Zp Z R h1 h2 hZ hR hprod hlim x c
  have hc : c = fun p => (Zp p 2)⁻¹ := by
    funext p
    simp only [c, x]
    field_simp [h1 p, h2 p]
  have hP : HasProd c (Z 2)⁻¹ := by
    rw [hc]
    exact hprod.inv₀ hZ
  have ht : ∏' p, c p = (Z 2)⁻¹ := hP.tprod_eq
  refine ⟨hP, ?_, ?_, ?_⟩
  · rw [ht, div_eq_mul_inv]
  · rw [ht]
    have := hlim.mul_const (Z 2)⁻¹
    refine this.congr' (Eventually.of_forall fun s => ?_)
    simp only [div_eq_mul_inv, mul_assoc]
  · intro p
    have hx : x p ≠ 0 := div_ne_zero (h1 p) (h2 p)
    show (Zp p 1)⁻¹ * x p = x p ↔ Zp p 1 = 1
    rw [mul_eq_right₀ hx, inv_eq_one]
