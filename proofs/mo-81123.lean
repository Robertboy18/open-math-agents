import OMAStatements.S_mo_81123

theorem OMA.solution : type_of% @OMA.S_mo_81123.main := by
  classical
  intro G instG instF
  letI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne (Nat.card G))⟩
  letI : Module.Finite ℂ (MonoidAlgebra ℂ G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)
  obtain ⟨n, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  refine ⟨n, d, e, fun i => Nat.pos_of_ne_zero (hd i).out, ?_⟩
  intro a
  let L := Algebra.lmul ℂ (MonoidAlgebra ℂ G) a
  have hu : L.det ≠ 0 ↔ ∀ i, (e a i).det ≠ 0 := calc
    L.det ≠ 0 ↔ IsUnit L.det := isUnit_iff_ne_zero.symm
    _ ↔ IsUnit L := (LinearMap.isUnit_iff_isUnit_det L).symm
    _ ↔ IsUnit a := by dsimp only [L]; rw [Algebra.lmul_isUnit_iff]
    _ ↔ IsUnit (e a) := (isUnit_map_iff e a).symm
    _ ↔ ∀ i, IsUnit (e a i) := Pi.isUnit_iff
    _ ↔ ∀ i, (e a i).det ≠ 0 := by
      simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simpa only [not_ne_iff, not_forall] using not_congr hu
