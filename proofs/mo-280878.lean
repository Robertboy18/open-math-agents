import OMAStatements.S_mo_280878

theorem OMA.solution : type_of% @OMA.S_mo_280878.main := by
  intro G _ _ i hi h hh
  let j := i.trans (MulAut.conj h⁻¹)
  have hj (g : G) : j g = h⁻¹ * i g * h := by
    change h⁻¹ * i g * (h⁻¹)⁻¹ = h⁻¹ * i g * h
    rw [inv_inv]
  have ih : i h = h⁻¹ := by
    simpa only [inv_inv] using congrArg (fun x : G => x⁻¹) hh.symm
  refine ⟨j, hj, ?_⟩
  intro g
  rw [hj (j g), hj g]
  simp only [map_mul, map_inv, hi, ih, inv_inv]
  group
