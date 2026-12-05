import OMAStatements.S_mo_318938

theorem OMA.solution : type_of% @OMA.S_mo_318938.main := by
  classical
  intro ι dim weight hpos _ inversion
  have hw (i : ι) : weight i = (dim i : ℝ) := by
    simpa [Finsupp.sum_single_index] using inversion (Finsupp.single i 1)
  refine ⟨hw, ?_⟩
  constructor
  · intro hinv i
    have hp : 0 < (dim i : ℝ) := by exact_mod_cast hpos i
    have he : (dim i : ℝ) = (dim i : ℝ)⁻¹ := (hw i).symm.trans (hinv i)
    have hs : (dim i : ℝ) ^ 2 = 1 := calc
      (dim i : ℝ) ^ 2 = (dim i : ℝ) * (dim i : ℝ) := pow_two _
      _ = (dim i : ℝ) * (dim i : ℝ)⁻¹ := congrArg (fun x : ℝ => (dim i : ℝ) * x) he
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hp)
    rcases sq_eq_one_iff.mp hs with h | h
    · exact_mod_cast h
    · linarith
  · intro hone i
    simp [hw i, hone i]
