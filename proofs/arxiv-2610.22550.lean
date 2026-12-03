import OMAStatements.S_arxiv_2610_22550

open OMA.S_arxiv_2610_22550 in
theorem OMA.aux_mean_2610_22550 {ι : Type*} [Fintype ι] (w x : ι → ℝ) (t : ℝ)
    (hw : (∑ i, w i) = 1) :
    mean w (fun i => mean w x + t * (x i - mean w x)) = mean w x := by
  have hm : (∑ i, w i * x i) = mean w x := rfl
  generalize mean w x = m at hm ⊢
  simp only [mean]
  have h : ∀ i, w i * (m + t * (x i - m)) = (m - t * m) * w i + t * (w i * x i) := by
    intro i; ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hw, hm]
  ring

open OMA.S_arxiv_2610_22550 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22550.main := by
  intro ι _ w x t hw
  unfold variance
  rw [OMA.aux_mean_2610_22550 w x t hw, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
