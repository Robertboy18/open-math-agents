import OMAStatements.S_mo_298284

theorem OMA.solution : type_of% @OMA.S_mo_298284.main := by
  intro c f d hc hf
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ => c ^ s) (c ^ (0:ℝ) * Real.log c) 0 :=
      Real.hasStrictDerivAt_const_rpow hc 0 |>.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => f s * c ^ s)
        (d * c ^ (0:ℝ) + f 0 * (c ^ (0:ℝ) * Real.log c)) 0 := hf.mul h1
    rw [Real.rpow_zero] at h2
    exact h2.congr_deriv (by ring)
  · intro hc1 hf0 h
    have hlog : Real.log c ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hc hc1
    have : f 0 * Real.log c ≠ 0 := mul_ne_zero hf0 hlog
    apply this
    linarith
