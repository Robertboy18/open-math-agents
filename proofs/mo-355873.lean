import OMAStatements.S_mo_355873

theorem OMA.solution : type_of% @OMA.S_mo_355873.main := by
  intro K L _ _ _ _ B i
  classical
  let : FiniteDimensional K L := B.finite
  let f := B.basis.coord i
  have hself : f (B.basis i) = 1 := by
    change (B.basis.repr (B.basis i)) i = 1
    rw [B.basis.repr_self]
    simp
  let d := Metric.infDist (B.basis i) (f.ker : Set L)
  have hd : 0 < d := by
    apply (f.ker.closed_of_finiteDimensional.notMem_iff_infDist_pos
      ⟨0, f.ker.zero_mem⟩).mp
    change f (B.basis i) ≠ 0
    rw [hself]
    exact one_ne_zero
  refine ⟨hd, ?_⟩
  intro a
  let x := ∑ j, a j • B.basis j
  have hx : f x = a i := congrFun (B.basis.repr_sum_self a) i
  suffices h : ‖a i‖ ≤ d⁻¹ * ‖x‖ by
    simpa only [d, f, x, B.basis_eq_pow] using h
  apply (le_inv_mul_iff₀ hd).mpr
  by_cases ha : a i = 0
  · simp [ha]
  have hker : B.basis i - (a i)⁻¹ • x ∈ (f.ker : Set L) := by
    change f (B.basis i - (a i)⁻¹ • x) = 0
    rw [map_sub, hself, map_smul, hx, smul_eq_mul, inv_mul_cancel₀ ha, sub_self]
  have hdist : d ≤ ‖a i‖⁻¹ * ‖x‖ := calc
    d ≤ dist (B.basis i) (B.basis i - (a i)⁻¹ • x) :=
      Metric.infDist_le_dist_of_mem hker
    _ = _ := by rw [dist_eq_norm, sub_sub_cancel, norm_smul, norm_inv]
  exact (le_inv_mul_iff₀' (norm_pos_iff.mpr ha)).mp hdist
