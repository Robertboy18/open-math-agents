import OMAStatements.S_mo_402483

theorem OMA.solution : type_of% @OMA.S_mo_402483.main := by
  intro f g x b hf hfd hgd
  have hne : f x ≠ 0 := ne_of_gt hf
  refine ⟨hfd.inv hne, ?_, ?_⟩
  · have h2 : HasDerivAt (fun t => (f t)^2) ((2:ℕ) * (f x)^(2-1) * g x) x := hfd.pow 2
    have h := (hgd.neg).div h2 (pow_ne_zero 2 hne)
    have h' : HasDerivAt (fun t => -(g t) / (f t)^2)
        ((-b * f x ^ 2 - (-(g x)) * ((2:ℕ) * f x ^ (2 - 1) * g x)) / (f x ^ 2) ^ 2) x := h
    refine h'.congr_deriv ?_
    rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hne)) (pow_ne_zero 3 hne)]
    norm_num
    ring
  · have h3 : 0 < (f x)^3 := pow_pos hf 3
    rw [div_nonneg_iff]
    constructor
    · intro h
      left
      exact ⟨by linarith, h3.le⟩
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · linarith
      · linarith
