import OMAStatements.S_mo_426113

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_426113.main := by
  intro M P tM cM fM tP E nE X hX
  dsimp only
  constructor
  · apply Set.eq_univ_of_forall
    intro p u hu
    obtain ⟨x, s, hs, hx⟩ := CompactSpace.tendsto_subseq u
    refine ⟨x, norm_eq_zero.mp ?_, s, hs, hx⟩
    exact tendsto_nhds_unique ((hX p).continuousAt.tendsto.comp hx)
      (hu.comp hs.tendsto_atTop)
  · suffices h : ∀ p : P, ∀ u : ℕ → M,
          Tendsto (fun n => ‖X p (u n)‖) atTop (𝓝 0) →
          ∃ x : M, X p x = 0 ∧ ∃ s : ℕ → ℕ, StrictMono s ∧
            Tendsto (u ∘ s) atTop (𝓝 x) by
      exact Filter.mem_of_superset Filter.univ_mem (fun p _ => h p)
    intro p u hu
    obtain ⟨x, s, hs, hx⟩ := CompactSpace.tendsto_subseq u
    refine ⟨x, norm_eq_zero.mp ?_, s, hs, hx⟩
    exact tendsto_nhds_unique ((hX p).continuousAt.tendsto.comp hx)
      (hu.comp hs.tendsto_atTop)
