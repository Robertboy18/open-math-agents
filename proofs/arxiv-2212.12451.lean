import OMAStatements.S_arxiv_2212_12451

lemma omaOddAntiRight {R : Type} [Ring R] {a b : R} (h : a * b = -(b * a))
    {k : ℕ} (hk : Odd k) : a * b ^ k = -(b ^ k * a) := by
  have hs : SemiconjBy a b (-b) := by
    change a * b = (-b) * a
    simpa only [neg_mul] using h
  have ht := hs.pow_right k
  change a * b ^ k = (-b) ^ k * a at ht
  simpa only [hk.neg_pow, neg_mul] using ht

lemma omaSumSquares {R ι : Type} [Ring R] (f : ι → R)
    (h : ∀ i j, i ≠ j → f i * f j = -(f j * f i)) (s : Finset ι) :
    ∑ i ∈ s, f i ^ 2 = (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hc : f i * (∑ j ∈ s, f j) = -((∑ j ∈ s, f j) * f i) := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j hj => h i j (fun e => hi (e ▸ hj)))
    simp only [Finset.sum_insert hi]
    rw [ih]
    simp only [pow_two, add_mul, mul_add]
    rw [hc]
    abel

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_12451.main := by
  intro R inst n M h k hk
  calc
    ∑ i, (M i ^ 2) ^ k = ∑ i, (M i ^ k) ^ 2 :=
      Finset.sum_congr rfl (fun i _ => pow_right_comm (M i) 2 k)
    _ = _ := by
      apply omaSumSquares (fun i => M i ^ k)
      intro i j hij
      apply omaOddAntiRight _ hk
      have ht := omaOddAntiRight (h j i hij.symm) hk
      rw [ht, neg_neg]
