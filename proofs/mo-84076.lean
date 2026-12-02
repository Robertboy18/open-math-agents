import OMAStatements.S_mo_84076

lemma mo84076_coord (t : ℝ) : (t ^ 2 - t) ^ 2 = 0 ↔ t = 0 ∨ t = 1 := by
  rw [sq_eq_zero_iff, show t ^ 2 - t = t * (t - 1) by rw [mul_sub, mul_one, sq],
    mul_eq_zero, sub_eq_zero]

lemma mo84076_nonneg {n : ℕ} (f : Fin n → ℝ) : 0 ≤ ∑ i, (f i) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact add_nonneg (sq_nonneg _) (ih (fun i => f i.succ))

lemma mo84076_sum {n : ℕ} (f : Fin n → ℝ) :
    (∑ i, (f i ^ 2 - f i) ^ 2) = 0 ↔ ∀ i, f i = 0 ∨ f i = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, add_eq_zero_iff_of_nonneg (sq_nonneg _)
      (mo84076_nonneg (fun i : Fin n => f i.succ ^ 2 - f i.succ)),
      mo84076_coord, ih (fun i => f i.succ), Fin.forall_fin_succ]

theorem OMA.solution : type_of% @OMA.S_mo_84076.main := by
  classical
  intro n
  have h : {x : Fin n → ℝ | ∑ i, (x i ^ 2 - x i) ^ 2 = 0} =
      (↑(Fintype.piFinset (fun _ : Fin n => ({0, 1} : Finset ℝ))) : Set (Fin n → ℝ)) := by
    apply Set.ext
    intro x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Fintype.mem_piFinset,
      Finset.mem_insert, Finset.mem_singleton, mo84076_sum]
  rw [h, Set.ncard_coe_finset, Fintype.card_piFinset_const, Finset.card_pair zero_ne_one]
