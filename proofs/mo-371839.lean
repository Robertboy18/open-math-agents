import OMAStatements.S_mo_371839

lemma OMA.mo371839_dim {K : Type*} [NontriviallyNormedField K] {d n : ℕ}
    (L : (Fin d → K) ≃L[K] (Fin n → K)) : d = n := by
  have h := L.toLinearEquiv.finrank_eq
  simpa [Module.finrank_fin_fun] using h

theorem OMA.solution : type_of% @OMA.S_mo_371839.main := by
  intro K _ _ _ ⟨n, f, h0, h1⟩
  have hb0 : ‖(0 : OMA.S_mo_371839.Coord K 0)‖ ≤ 1 := by rw [norm_zero]; exact zero_le_one
  have hb1 : ‖(0 : OMA.S_mo_371839.Coord K 1)‖ ≤ 1 := by rw [norm_zero]; exact zero_le_one
  obtain ⟨g0, L0, -, -⟩ := h0 ⟨0, hb0⟩
  obtain ⟨g1, L1, -, -⟩ := h1 ⟨0, hb1⟩
  have e0 := OMA.mo371839_dim L0
  have e1 := OMA.mo371839_dim L1
  omega
