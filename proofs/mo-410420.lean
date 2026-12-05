import OMAStatements.S_mo_410420

theorem OMA.solution : type_of% @OMA.S_mo_410420.main := by
  intro Γ A B C
  refine ⟨⟨fun d γ x y => d ⟨⟨γ, x⟩, y⟩, fun e p => e p.1.1 p.1.2 p.2, ?_, ?_⟩, ?_, ?_⟩
  · intro d
    rfl
  · intro e
    rfl
  · intro d γ x y
    rfl
  · intro d
    refine ⟨fun Δ σ c δ => d ⟨⟨σ δ, (c δ).1⟩, (c δ).2⟩, ?_, ?_⟩
    · intro Δ σ a b δ
      rfl
    · intro elim' h'
      funext Δ σ c δ
      exact (h' Δ σ (fun i => (c i).1) (fun i => (c i).2) δ)
