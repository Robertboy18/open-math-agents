import OMAStatements.S_mo_449793

open scoped BigOperators

lemma sumTwoBitValues (g : Bool → Bool → ℚ) :
    (∑ f : Fin 2 → Bool, g (f 0) (f 1)) =
      (g true true + g true false) + (g false true + g false false) := by
  calc
    _ = ∑ p : Bool × Bool, g p.1 p.2 :=
      Fintype.sum_equiv (piFinTwoEquiv (fun _ => Bool)) _ _ (fun _ => rfl)
    _ = _ := by simp only [Fintype.sum_prod_type, Fintype.sum_bool]

theorem OMA.solution : type_of% @OMA.S_mo_449793.main := by
  constructor
  · rw [sumTwoBitValues (fun a b =>
      (((if a then (1 : ℚ) else -1) + (if b then 1 else -1)) / 2) ^ 2)]
    norm_num
  · rw [sumTwoBitValues (fun a b =>
      (((if a then (1 : ℚ) else -1) - (if b then 1 else -1)) / 2) ^ 2)]
    norm_num
