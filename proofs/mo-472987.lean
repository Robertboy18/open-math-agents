import OMAStatements.S_mo_472987

open scoped Topology
open TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_472987.main := by
  refine ⟨continuous_top, ?_, ?_⟩
  · intro Y f _
    refine ⟨f, ⟨continuous_top, rfl⟩, ?_⟩
    intro g hg
    exact hg.2
  · rw [induced_top]
    intro h
    have ho : IsOpen[⊤] ({true} : Set Bool) := by
      rw [h]
      trivial
    rcases (TopologicalSpace.isOpen_top_iff _).mp ho with he | hu
    · have ht : true ∈ ({true} : Set Bool) := by simp
      rw [he] at ht
      exact ht
    · have hf : false ∈ ({true} : Set Bool) := by
        rw [hu]
        trivial
      simpa using hf
