import OMAStatements.S_mo_403687

namespace OMA.P_mo_403687

-- Adapted from Mathlib Analysis/LocallyConvex/SeparatingDual.lean
-- (exists_eq_one_ne_zero_of_ne_zero_pair), algebraic dual version.
theorem exists_dual_pair {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ f : Module.Dual K V, f x = 1 ∧ f y ≠ 0 := by
  obtain ⟨u, ux⟩ := Module.Projective.exists_dual_eq_one K hx
  rcases ne_or_eq (u y) 0 with uy | uy
  · exact ⟨u, ux, uy⟩
  obtain ⟨v, vy⟩ := Module.Projective.exists_dual_eq_one K hy
  rcases ne_or_eq (v x) 0 with vx | vx
  · exact ⟨(v x)⁻¹ • v, by simp [inv_mul_cancel₀ vx], by simp [vx, vy]⟩
  · exact ⟨u + v, by simp [ux, vx], by simp [uy, vy]⟩

-- Adapted from Mathlib Analysis/LocallyConvex/SeparatingDual.lean
-- (exists_continuousLinearEquiv_apply_eq), algebraic version.
theorem exists_equiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ A : V ≃ₗ[K] V, A x = y := by
  obtain ⟨G, Gx, Gy⟩ := exists_dual_pair (K := K) hx hy
  let A : V ≃ₗ[K] V :=
  { toFun := fun z ↦ z + G z • (y - x)
    invFun := fun z ↦ z + ((G y)⁻¹ * G z) • (x - y)
    map_add' := fun a b ↦ by simp [add_smul]; abel
    map_smul' := by simp [smul_smul]
    left_inv := fun z ↦ by
      simp only [smul_eq_mul, map_add, map_smul, map_sub, Gx, mul_sub, mul_one, add_sub_cancel]
      rw [mul_comm (G z), ← mul_assoc, inv_mul_cancel₀ Gy]
      simp only [smul_sub, one_mul]
      abel
    right_inv := fun z ↦ by
      simp only [map_add, map_smul, map_sub, Gx, smul_eq_mul, mul_sub, mul_one]
      rw [mul_comm _ (G y), ← mul_assoc, mul_inv_cancel₀ Gy]
      simp only [smul_sub, one_mul, add_sub_cancel]
      abel }
  exact ⟨A, show x + G x • (y - x) = y by simp [Gx]⟩

end OMA.P_mo_403687

theorem OMA.solution : type_of% @OMA.S_mo_403687.main := by
  intro K V _ _ _ _ x y hx hy
  exact OMA.P_mo_403687.exists_equiv hx hy
