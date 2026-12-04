import OMAStatements.S_mo_483610

theorem OMA.solution : type_of% @OMA.S_mo_483610.main := by
  intro C c₁ c₂ c₃ f hf
  have hd : ∀ y : ℝ, deriv f y = 3 * c₃ * y ^ 2 + 2 * c₂ * y + c₁ := by
    intro y
    have h : HasDerivAt f (c₃ * (3 * y ^ 2) + c₂ * (2 * y) + c₁ * 1 + 0) y := by
      have hf' : f = fun x => c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + C := funext hf
      rw [hf']
      have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * y ^ 2) y := by
        simpa using hasDerivAt_pow 3 y
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * y) y := by
        simpa using hasDerivAt_pow 2 y
      exact (((h3.const_mul c₃).add (h2.const_mul c₂)).add
        ((hasDerivAt_id y).const_mul c₁)).add (hasDerivAt_const y C)
    rw [h.deriv]; ring
  refine ⟨by rw [hf]; ring, fun x => ?_⟩
  rw [hd, hd, hf, hf]; ring
