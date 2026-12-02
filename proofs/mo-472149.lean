import OMAStatements.S_mo_472149

theorem OMA.solution : type_of% @OMA.S_mo_472149.main := by
  intro n M h π
  have uniq (v a b : Fin n) (ha : (M.map π.toEmbedding).Adj v a)
      (hb : (M.map π.toEmbedding).Adj v b) : a = b := by
    obtain ⟨x, rfl⟩ := π.surjective v
    obtain ⟨y, rfl⟩ := π.surjective a
    obtain ⟨z, rfl⟩ := π.surjective b
    have hy : M.Adj x y := SimpleGraph.map_adj_apply.mp ha
    have hz : M.Adj x z := SimpleGraph.map_adj_apply.mp hb
    exact congrArg π ((h x).unique hy hz)
  intro v c hc
  exact hc.snd_ne_penultimate
    (uniq v c.snd c.penultimate (c.adj_snd hc.not_nil) (c.adj_penultimate hc.not_nil).symm)
