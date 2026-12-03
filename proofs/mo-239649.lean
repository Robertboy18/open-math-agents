import OMAStatements.S_mo_239649

theorem OMA.solution : type_of% @OMA.S_mo_239649.main := by
  intro f g z hg
  have hg' : Complex.normSq g ≠ 0 := fun h => hg (Complex.normSq_eq_zero.mp h)
  have hgp : 0 < Complex.normSq g := Complex.normSq_pos.mpr hg
  have hf : 0 ≤ Complex.normSq f := Complex.normSq_nonneg f
  have hz : 0 ≤ Complex.normSq z := Complex.normSq_nonneg z
  have h1 : f / g - z = (f - z * g) / g := by field_simp
  have h2 : (1 + Complex.normSq z) ≠ 0 := by positivity
  have h3 : Complex.normSq f + Complex.normSq g ≠ 0 := by positivity
  rw [h1, Complex.normSq_div, Complex.normSq_div]
  generalize Complex.normSq (f - z * g) = a
  generalize Complex.normSq f = b at *
  generalize Complex.normSq g = c at *
  generalize Complex.normSq z = d at *
  have h4 : 1 + b / c = (b + c) / c := by field_simp; ring
  rw [h4]
  field_simp
