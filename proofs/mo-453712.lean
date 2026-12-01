import OMAStatements.S_mo_453712

open OMA.S_mo_453712

def coneRays (i r : Fin 3) : ℤ :=
  if r = 0 then 1 else if r = i then 2 else 0

lemma coneRays_det : (Matrix.of fun r c => coneRays c r).det ≠ 0 := by
  rw [Matrix.det_fin_three]
  decide

lemma coneRays_primitive (i : Fin 3) : Primitive (coneRays i) := by
  intro k u h
  apply Int.eq_one_or_neg_one_of_mul_eq_one (v := u 0)
  simpa [coneRays, Pi.smul_apply] using (congrFun h 0).symm

lemma coneRays_parity (B : Matrix (Fin 3) (Fin 3) ℤ) (i : Fin 3) :
    (B.mulVec (coneRays i) 0) % 2 = B 0 0 % 2 := by
  fin_cases i <;>
    norm_num [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, coneRays] <;> omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453712.main) := by
  intro h
  obtain ⟨B, _, i, j, _, hi, hj⟩ := h coneRays coneRays_det coneRays_primitive
  have he := (coneRays_parity B i).trans (coneRays_parity B j).symm
  rw [hi, hj] at he
  norm_num [Pi.single_apply] at he
