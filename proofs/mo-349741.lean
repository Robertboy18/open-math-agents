import OMAStatements.S_mo_349741

theorem OMA.solution : type_of% @OMA.S_mo_349741.main := by
  intro n hn a b x y z S T hS hT hex
  obtain ⟨f, hfb, hf⟩ := hex
  have key : f a * y = x * y + z := by
    rw [← hT, ← hfb, ← hf, hS, map_mul]
  have h2 := congrArg (MvPolynomial.eval (fun i : Fin n => if i.val = 2 then (1 : ZMod 2) else 0)) key
  simp only [map_mul, map_add, y, x, z, MvPolynomial.eval_X] at h2
  simp at h2
