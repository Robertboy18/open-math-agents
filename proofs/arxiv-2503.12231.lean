import OMAStatements.S_arxiv_2503_12231

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_12231.main := by
  intro φ c α₁ α₂ h
  have hψ : ((SchwartzMap.derivCLM ℂ ℂ φ : SchwartzMap ℝ ℂ) : ℝ → ℂ) = deriv φ :=
    funext fun x => SchwartzMap.derivCLM_apply ℂ φ x
  have hlim : Filter.Tendsto (deriv φ) Filter.atTop (nhds 0) := by
    rw [← hψ]
    exact (SchwartzMap.derivCLM ℂ ℂ φ).tendsto_cocompact.mono_left atTop_le_cocompact
  have hG : ∀ x, HasDerivAt
      (fun x => ((c : ℂ) ^ 2 - α₁) * deriv φ x - α₂ / 3 * (deriv φ x) ^ 3) 0 x := by
    intro x
    have h1 : HasDerivAt (deriv φ) (deriv (deriv φ) x) x := by
      have := (SchwartzMap.derivCLM ℂ ℂ φ).hasDerivAt x
      rw [hψ] at this
      exact this
    have h2 : HasDerivAt
        (fun x => ((c : ℂ) ^ 2 - α₁) * deriv φ x - α₂ / 3 * (deriv φ x) ^ 3) _ x :=
      (h1.const_mul ((c : ℂ) ^ 2 - α₁)).sub ((h1.pow 3).const_mul (α₂ / 3))
    refine h2.congr_deriv ?_
    rw [← h x]
    push_cast
    ring
  have hconst := is_const_of_deriv_eq_zero (fun x => (hG x).differentiableAt)
    (fun x => (hG x).deriv)
  have hlimG : Filter.Tendsto
      (fun x => ((c : ℂ) ^ 2 - α₁) * deriv φ x - α₂ / 3 * (deriv φ x) ^ 3)
      Filter.atTop (nhds (((c : ℂ) ^ 2 - α₁) * 0 - α₂ / 3 * 0 ^ 3)) :=
    (hlim.const_mul _).sub ((hlim.pow 3).const_mul _)
  intro x
  have hc : Filter.Tendsto
      (fun y => ((c : ℂ) ^ 2 - α₁) * deriv φ y - α₂ / 3 * (deriv φ y) ^ 3)
      Filter.atTop (nhds (((c : ℂ) ^ 2 - α₁) * deriv φ x - α₂ / 3 * (deriv φ x) ^ 3)) := by
    have : (fun y => ((c : ℂ) ^ 2 - α₁) * deriv φ y - α₂ / 3 * (deriv φ y) ^ 3)
        = fun _ => ((c : ℂ) ^ 2 - α₁) * deriv φ x - α₂ / 3 * (deriv φ x) ^ 3 :=
      funext fun y => hconst y x
    rw [this]
    exact tendsto_const_nhds
  have := tendsto_nhds_unique hc hlimG
  rw [this]
  ring
