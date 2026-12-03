import OMAStatements.S_arxiv_2209_06757

open OMA.S_arxiv_2209_06757
open scoped Matrix Matrix.Norms.L2Operator

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_06757.main := by
  intro n A₀ Aτ τ _ root hroot
  obtain ⟨v, hv, he⟩ := hroot
  let x : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v
  have hx : x ≠ 0 := (WithLp.toLp_eq_zero 2).ne.mpr hv
  let M := characteristicMatrix A₀ Aτ τ root
  change M *ᵥ v = root • v at he
  have h := Matrix.l2_opNorm_mulVec M x
  change ‖(WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace ℂ (Fin n))‖ ≤ ‖M‖ * ‖x‖ at h
  rw [he, WithLp.toLp_smul, norm_smul] at h
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hx)).mp h
