import OMAStatements.S_mo_358971

open OMA.S_mo_358971 in
lemma OMA.S_mo_358971.pointwise_aux : ∀ i j : Fin 4, i ≠ j →
    ends i j 0 - ends i j 1 + ends i j 2 - ends i j 3 = 2 * sign i j := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_358971.main := by
  intro E _ side A _ p q geom hpq hgeom e
  rw [hgeom e 0, hgeom e 1, hgeom e 2, hgeom e 3, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl (fun a _ => OMA.S_mo_358971.pointwise_aux (p e a) (q e a) (hpq e a)),
    ← Finset.mul_sum, Int.mul_ediv_cancel_left _ (by norm_num)]
