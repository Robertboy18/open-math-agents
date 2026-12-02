import OMAStatements.S_arxiv_2608_28484

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_28484.main := by
  intro ι R _ _ _ E _ w
  change _ = ∑ σ : Equiv.Perm ι, ∏ j, ∑ e, w (σ j) j e
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro σ _
  exact (Fintype.prod_sum (fun j (e : E (σ j) j) => w (σ j) j e)).symm
