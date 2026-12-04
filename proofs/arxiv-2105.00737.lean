import OMAStatements.S_arxiv_2105_00737

open OMA.S_arxiv_2105_00737

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_00737.main := by
  intro n m a b α κ t x y hn hα hα' hκ ht hs
  have h : interaction n m a b α κ t x y m n =
      interaction n m a b α κ t x y n m := by
    funext modes
    unfold interaction
    ring
  simp [h, hasSum_zero]
