import OMAStatements.S_mo_116080

/-! Disproof: at q = 2 (μ = 3/4), the prescribed basis values give
(B*C)(e 0) = μ^2 • e 3 but (C*B)(e 0) = (q*μ^2) • e 3, contradicting B*C = C*B. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116080.main) := by
  intro h
  obtain ⟨A, B, C, D, h1, h2⟩ := h 2 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, -, -, -, hB0, hB1, -, -, hC0, -, hC2, -, -⟩ := h1
  obtain ⟨-, -, -, -, hBC, -⟩ := h2
  have h3 := congrArg (fun T : Module.End ℂ OMA.S_mo_116080.V => T (OMA.S_mo_116080.e 0) 3) hBC
  simp only [Module.End.mul_apply, hB0, hC0, map_smul, hC2, hB1] at h3
  simp [OMA.S_mo_116080.e] at h3
  norm_num at h3
