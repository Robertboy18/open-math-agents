import OMAStatements.S_mo_86096

theorem OMA.solution : type_of% @OMA.S_mo_86096.main := by
  intro N hN χ hadd hx
  rintro ⟨χ', h1, h2⟩
  obtain ⟨x, hx⟩ := hx
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective x
  have hδ : (!![1, b; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) ∈ OMA.S_mo_86096.Gamma1 N := by
    simp [OMA.S_mo_86096.Gamma1, Matrix.det_fin_two]
  have hγ : (!![1, 2 * b; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) ∈ OMA.S_mo_86096.Gamma1 N := by
    simp [OMA.S_mo_86096.Gamma1, Matrix.det_fin_two]
  have hα : (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ) ∈ OMA.S_mo_86096.Delta N := by
    simp [OMA.S_mo_86096.Delta, Matrix.det_fin_two]
  have hmul : (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 2 * b; 0, 1]
      = !![1, b; 0, 1] * !![1, 0; 0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have e1 := h1 _ hδ
  have e2 := h2 _ hα _ hγ _ hδ hmul
  rw [e1] at e2
  have e3 : χ ((b : ℤ) : ZMod N) = χ (b : ZMod N) * χ (b : ZMod N) := by
    rw [← hadd]
    simpa [two_mul] using e2
  apply hx
  have := mul_left_cancel (a := χ (b : ZMod N)) (b := 1) (c := χ (b : ZMod N)) (by rw [mul_one]; exact e3)
  exact this.symm
