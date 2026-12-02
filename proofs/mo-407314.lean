import OMAStatements.S_mo_407314

private lemma plane_deriv (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    fderiv ℝ (fun z => A.mulVec z) u v = A.mulVec v := by
  let L := LinearMap.toContinuousLinearMap A.mulVecLin
  change (fderiv ℝ (⇑L) u) v = L v
  rw [L.fderiv]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407314.main) := by
  rintro ⟨N, hdef, C, hC, hbound⟩
  let u : Fin 2 → ℝ := ![1, 0]
  let v : Fin 2 → ℝ := ![0, 1]
  have hu : u ≠ 0 := by
    intro h
    have hh := congrFun h 0
    change (1 : ℝ) = 0 at hh
    norm_num at hh
  have hv : v ≠ 0 := by
    intro h
    have hh := congrFun h 1
    change (1 : ℝ) = 0 at hh
    norm_num at hh
  let x : {z : Fin 2 → ℝ // z ≠ 0} := ⟨u, hu⟩
  have hpos : 0 < N x v :=
    lt_of_le_of_ne (apply_nonneg (N x) v) (fun h => hv (hdef x v h.symm))
  have hs : 0 < C + 1 := by linarith
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, C + 1]
  have hd : A.det ≠ 0 := by
    simpa [A, Matrix.det_fin_two] using hs.ne'
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero A hd
  have hfix : x.1 = g.1.mulVec x.1 := by
    change u = A.mulVec u
    funext i
    fin_cases i <;> simp [A, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have heig : A.mulVec v = (C + 1) • v := by
    funext i
    fin_cases i <;> simp [A, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hh := hbound g x x hfix v
  change N x (fderiv ℝ (fun z => A.mulVec z) u v) ≤ C * N x v at hh
  rw [plane_deriv, heig, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hs] at hh
  linarith
