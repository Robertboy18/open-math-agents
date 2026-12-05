import OMAStatements.S_mo_356752
theorem OMA.solution : type_of% @OMA.S_mo_356752.main := by
  intro Cx Cy dC ax ay da omega degL degV hda hdC
  intro Ax Ay FA Bx By FB
  have hdC' : dC 0 0 + dC 1 1 = (degV : ℂ) * omega := by
    rw [← hdC]; simp [Matrix.trace, Fin.sum_univ_two]
  have h1 : FA.trace = 0 := by
    simp [FA, Ax, Ay, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
    ring
  have h2 : FB = FA - (((degL : ℂ) * omega) • 1) + (((degV : ℂ) / 2 * omega) • 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [FB, FA, Bx, By, Ax, Ay, hda, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply] <;>
      first | ring1 | linear_combination (1 / 2 : ℂ) * hdC'
  refine ⟨h1, h2, ?_⟩
  intro s
  rw [h2, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
