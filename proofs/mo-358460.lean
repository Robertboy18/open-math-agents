import OMAStatements.S_mo_358460

open scoped BigOperators

namespace OMA.S_mo_358460.Aux

theorem conv_part {G : Type*} [Group G] [Fintype G] {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : G →* Matrix.GeneralLinearGroup n ℂ) (w f : G → ℂ) :
    ∑ x, (∑ g, w g * f (g⁻¹ * x)) • (ρ x : Matrix n n ℂ) =
      OMA.S_mo_358460.fourier w ρ * OMA.S_mo_358460.fourier f ρ := by
  unfold OMA.S_mo_358460.fourier
  rw [Finset.sum_mul_sum]
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun y => ?_
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, map_mul, Units.val_mul,
    smul_mul_smul_comm, mul_smul]

end OMA.S_mo_358460.Aux

theorem OMA.solution : type_of% @OMA.S_mo_358460.main := by
  intro G _ _ n _ _ ρ w f
  have h : ∀ x, OMA.S_mo_358460.laplacian w f x =
      (∑ g, w g) * f x - ∑ g, w g * f (g⁻¹ * x) := by
    intro x
    simp only [OMA.S_mo_358460.laplacian, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [sub_mul, smul_mul_assoc, one_mul, ← OMA.S_mo_358460.Aux.conv_part ρ w f]
  unfold OMA.S_mo_358460.fourier
  simp only [h, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, mul_smul]
