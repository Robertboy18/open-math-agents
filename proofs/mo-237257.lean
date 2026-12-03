import OMAStatements.S_mo_237257

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_237257.main := by
  intro Ω _ μ n X c v hL hI hV
  rw [variance_const_mul]
  have hsum : (fun ω => ∑ i, X i ω) = ∑ i, X i := by
    funext ω
    simp [Finset.sum_apply]
  rw [hsum, IndepFun.variance_sum (fun i _ => hL i) (fun i _ j _ hij => hI i j hij)]
  simp [hV, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
