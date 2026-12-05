import OMAStatements.S_mo_203065

def pauliR : OMA.S_mo_203065.G → OMA.S_mo_203065.M
  | (false, false) => !![1, 0; 0, 1]
  | (true, false) => !![0, 1; 1, 0]
  | (false, true) => !![1, 0; 0, -1]
  | (true, true) => !![0, -1; 1, 0]

theorem pauliR_ff : pauliR (false, false) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliR]

theorem pauliR_unit (g : OMA.S_mo_203065.G) : IsUnit (pauliR g) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  rcases g with ⟨_ | _, _ | _⟩ <;> simp [pauliR, Matrix.det_fin_two]

theorem pauliR_proj (g h : OMA.S_mo_203065.G) :
    ∃ c : ℂ, c ≠ 0 ∧ pauliR g * pauliR h = c • pauliR (OMA.S_mo_203065.mul g h) := by
  rcases g with ⟨_ | _, _ | _⟩ <;> rcases h with ⟨_ | _, _ | _⟩ <;>
  first
  | (refine ⟨1, one_ne_zero, ?_⟩
     ext i j; fin_cases i <;> fin_cases j <;>
       simp [pauliR, OMA.S_mo_203065.mul, Matrix.mul_apply, Fin.sum_univ_two]; done)
  | (refine ⟨-1, by norm_num, ?_⟩
     ext i j; fin_cases i <;> fin_cases j <;>
       simp [pauliR, OMA.S_mo_203065.mul, Matrix.mul_apply, Fin.sum_univ_two])

theorem pauliR_nolift : ¬ ∃ s : OMA.S_mo_203065.G → ℂ, (∀ g, s g ≠ 0) ∧
    ∀ g h, (s g • pauliR g) * (s h • pauliR h) =
      s (OMA.S_mo_203065.mul g h) • pauliR (OMA.S_mo_203065.mul g h) := by
  rintro ⟨s, hs, hmul⟩
  have h1 := congrFun (congrFun (hmul (true, false) (false, true)) 0) 1
  have h2 := congrFun (congrFun (hmul (false, true) (true, false)) 0) 1
  simp [pauliR, OMA.S_mo_203065.mul, Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
  have ha := hs (true, false)
  have hb := hs (false, true)
  have : s (true, false) * s (false, true) = 0 := by linear_combination (h1 + h2) / 2
  rcases mul_eq_zero.1 this with h | h
  · exact ha h
  · exact hb h

theorem OMA.solution : type_of% @OMA.S_mo_203065.main := by
  exact ⟨pauliR, pauliR_ff, pauliR_unit, pauliR_proj, pauliR_nolift⟩
