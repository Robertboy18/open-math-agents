import OMAStatements.S_mo_381772

theorem OMA.solution : type_of% @OMA.S_mo_381772.main := by
  intro x y p q
  rw [Ideal.mem_span_pair]
  exact ⟨3 * x, -2, by simp only [p, q]; ring⟩
