import OMAStatements.S_arxiv_2611_18946

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_18946.main := by
  intro ι charge flow start n h i
  have key : (∑ k ∈ Finset.range n, flow i (start + k + 1)) =
      charge i start - charge i (start + n) := by
    have h1 : (∑ k ∈ Finset.range n, flow i (start + k + 1)) =
        ∑ k ∈ Finset.range n, (charge i (start + k) - charge i (start + (k + 1))) := by
      apply Finset.sum_congr rfl
      intro k hk
      have := h i k (Finset.mem_range.mp hk)
      rw [Nat.add_assoc] at this
      rw [Nat.add_assoc]
      linarith
    rw [h1, Finset.sum_range_sub' (fun k => charge i (start + k))]
    simp
  refine ⟨key, fun hc => ?_⟩
  rw [key, hc, sub_self]
