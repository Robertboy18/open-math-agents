import OMAStatements.S_mo_243301

theorem OMA.solution : type_of% @OMA.S_mo_243301.main := by
  intro lam u₀
  refine ⟨by simp, fun t => ?_, fun t => ?_⟩
  · have h : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * lam * s) * u₀)
        (Complex.exp (Complex.I * lam * t) * (Complex.I * lam * ((1 : ℝ) : ℂ)) * u₀) t :=
      (((hasDerivAt_id t).ofReal_comp.const_mul (Complex.I * (lam : ℂ))).cexp).mul_const u₀
    refine h.congr_deriv ?_
    push_cast
    ring
  · rw [norm_mul, Complex.norm_exp]
    simp [Complex.mul_re]
