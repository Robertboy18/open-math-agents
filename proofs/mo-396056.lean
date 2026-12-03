import OMAStatements.S_mo_396056

theorem OMA.solution : type_of% @OMA.S_mo_396056.main := by
  intro ε hε
  refine ⟨ε / 2, by linarith, by linarith, fun x hx _ => ?_⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
    linarith
  rcases lt_or_gt_of_ne hx0 with h | h
  · have h1 : deriv (fun y : ℝ => |y|) x = -1 := (hasDerivAt_abs_neg h).deriv
    rw [h1]; norm_num
  · have h1 : deriv (fun y : ℝ => |y|) x = 1 := (hasDerivAt_abs_pos h).deriv
    rw [h1]; norm_num
