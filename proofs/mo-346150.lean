import OMAStatements.S_mo_346150

-- Darboux property of derivatives: the step function is not a second derivative.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346150.main) := by
  intro h
  obtain ⟨u, hu⟩ := h Set.univ isOpen_univ isConnected_univ (fun x => if x < 0 then 0 else 1)
  have key := exists_hasDerivWithinAt_eq_of_gt_of_lt (a := (-1 : ℝ)) (b := 0) (f := deriv u)
    (f' := fun x : ℝ => if x < 0 then (0 : ℝ) else 1) (m := 1 / 2) (by norm_num)
    (fun x _ => (hu x (Set.mem_univ x)).2.hasDerivWithinAt) (by norm_num) (by norm_num)
  obtain ⟨x, hx, hx2⟩ := key
  have hx0 : x < 0 := hx.2
  simp only [hx0, if_true] at hx2
  norm_num at hx2
