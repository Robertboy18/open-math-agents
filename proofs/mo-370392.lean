import OMAStatements.S_mo_370392
theorem OMA.S_mo_370392.moment_formula (L : ℝ) (hL : 0 < L) (n : ℕ) :
    OMA.S_mo_370392.moment L n = (1 - (-1 : ℝ)^(n+1)) * L^n / (2*((n:ℝ)+1)) := by
  have hL' : L ≠ 0 := hL.ne'
  have hn : (n:ℝ) + 1 ≠ 0 := by positivity
  unfold OMA.S_mo_370392.moment
  rw [integral_pow, neg_pow (L) (n+1)]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_370392.main := by
  intro L hL
  have h := OMA.S_mo_370392.moment_formula L hL
  have h1 := h 1
  have h2 := h 2
  have h4 := h 4
  norm_num at h1 h2 h4
  have key : OMA.S_mo_370392.moment L 4 - 3 * (OMA.S_mo_370392.moment L 2)^2 = -(2/15)*L^4 := by
    rw [h2, h4]; ring
  refine ⟨h, h1, key, ?_⟩
  intro heq
  have : 0 < L^4 := by positivity
  rw [heq] at key
  linarith
