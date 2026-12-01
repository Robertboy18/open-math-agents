import OMAStatements.S_mo_262980

theorem OMA.solution : type_of% @OMA.S_mo_262980.main := by
  intro a b
  let f : ℝ → ℝ := fun x => if 0 ≤ a*x+b then 1 else 0
  change ∃ u v : ℝ, ∀ x : ℝ, (x = -1 ∨ x = 1) → u*x+v = f x
  refine ⟨(f 1 - f (-1)) / 2, (f 1 + f (-1)) / 2, ?_⟩
  rintro x (rfl | rfl) <;> ring
