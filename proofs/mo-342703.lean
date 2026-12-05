import OMAStatements.S_mo_342703

open Cardinal Module

theorem OMA.solution : type_of% @OMA.S_mo_342703.main := by
  classical
  let e : (ℝ →+ ℝ) ≃ (ℝ →ₗ[ℚ] ℝ) :=
    { toFun := fun f => f.toRatLinearMap
      invFun := fun f => f.toAddMonoidHom
      left_inv := fun _ => rfl
      right_inv := fun f => by ext; rfl }
  let ι : Type := Basis.ofVectorSpaceIndex ℚ ℝ
  let b : Basis ι ℚ ℝ := Basis.ofVectorSpace ℚ ℝ
  have hi : Cardinal.mk ι = 𝔠 := b.mk_eq_rank''.trans Real.rank_rat_real
  refine ⟨?_, ?_, power_self_eq aleph0_le_continuum, ?_⟩
  · calc
      Cardinal.mk (ℝ →+ ℝ) = Cardinal.mk (ℝ →ₗ[ℚ] ℝ) := mk_congr e
      _ = Cardinal.mk (ι → ℝ) := mk_congr (b.constr ℚ).symm.toEquiv
      _ = Cardinal.mk ℝ ^ Cardinal.mk ι := (power_def ℝ ι).symm
      _ = 𝔠 ^ 𝔠 := by rw [mk_real, hi]
  · rw [mk_perm_eq_self_power, mk_real]
  · let E : {f : ℝ →+ ℝ // Continuous f} ≃ ℝ :=
      { toFun := fun f => f.val 1
        invFun := fun c =>
          ⟨{ toFun := fun x => x * c
             map_zero' := zero_mul c
             map_add' := fun x y => add_mul x y c }, continuous_id.mul continuous_const⟩
        left_inv := by
          intro f
          apply Subtype.ext
          apply AddMonoidHom.ext
          intro x
          change x * f.val 1 = f.val x
          simpa only [smul_eq_mul, mul_one] using
            (map_real_smul f.val f.property x (1 : ℝ)).symm
        right_inv := fun c => one_mul c }
    exact (mk_congr E).trans mk_real
