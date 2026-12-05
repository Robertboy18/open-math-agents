import OMAStatements.S_mo_341720

open Matrix OMA.S_mo_341720

theorem OMA.solution : type_of% @OMA.S_mo_341720.main := by
  have hev : E *ᵥ v = ![1, 0] := by
    funext i
    fin_cases i <;> norm_num [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, E, v]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S_mo_341720.comm, H, E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S_mo_341720.comm, H, F, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S_mo_341720.comm, E, F, H, Matrix.mul_apply, Fin.sum_univ_two]
  · funext i
    fin_cases i <;> norm_num [F, v, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
  · funext i
    fin_cases i <;> norm_num [H, v, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
  · rw [hev]
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [E, F, S_mo_341720.J, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H, S_mo_341720.J, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
  · intro z hz
    simpa [q, v, Pi.smul_apply] using pow_pos (norm_pos_iff.mpr hz) 2
  · norm_num [q, v]
  · rw [hev]
    norm_num [q]
  · norm_num [S_mo_341720.J, Matrix.det_fin_two]
