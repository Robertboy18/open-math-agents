import OMAStatements.S_mo_474741

open Filter
open scoped Topology

/-- The map `p ↦ (fun _ => (p.1 0)^2)` is analytic at the origin. -/
lemma OMA.mo474741_analytic :
    AnalyticAt ℝ (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) =>
      fun _ : Fin 1 => (p.1 0) ^ 2) 0 := by
  have h : AnalyticAt ℝ (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) => p.1 0) 0 :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ)))).analyticAt 0
  exact analyticAt_pi_iff.mpr (fun _ => h.pow 2)

/-- The derivative of `x ↦ (fun _ => (x 0)^2)` at the origin vanishes. -/
lemma OMA.mo474741_fderiv :
    fderiv ℝ (fun x : Fin 1 → ℝ => fun _ : Fin 1 => (x 0) ^ 2) 0 = 0 := by
  have h0 : HasFDerivAt (fun x : Fin 1 → ℝ => x 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun x : Fin 1 → ℝ => (x 0) ^ 2) (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) 0 := by
    have := h0.pow 2
    simpa using this
  have h2 : HasFDerivAt (fun x : Fin 1 → ℝ => fun _ : Fin 1 => (x 0) ^ 2)
      (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) 0 := by
    rw [hasFDerivAt_pi']
    intro i
    simpa using h1
  exact h2.fderiv

/-- Counterexample with `n = 1`, `f (x, y, z) = x 0 ^ 2` and `X = 0`: the hypotheses hold,
but `f (x, φ x, φ (φ x)) = x 0 ^ 2` is nonzero arbitrarily close to the origin. -/
theorem OMA.solution : type_of% @OMA.S_mo_474741.main := by
  intro h
  obtain ⟨φ, -, -, hev⟩ := h 1 (fun p => fun _ => (p.1 0) ^ 2) OMA.mo474741_analytic
    (by funext i; simp) ⟨0, by
      simp only [ContinuousLinearMap.comp_zero, add_zero]
      exact OMA.mo474741_fderiv⟩
  have hc : Tendsto (fun t : ℝ => (fun _ : Fin 1 => t)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have : Continuous (fun t : ℝ => (fun _ : Fin 1 => t)) := continuous_pi (fun _ => continuous_id)
    have h0 := this.tendsto 0
    exact (h0.mono_left nhdsWithin_le_nhds)
  have h1 := hc.eventually hev
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
  have := congrFun ht1 0
  simp at this
  exact ht2 this
