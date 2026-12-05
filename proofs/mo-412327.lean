import OMAStatements.S_mo_412327

theorem OMA.solution : type_of% @OMA.S_mo_412327.main := by
  intro n X S hX _ hS
  classical
  have htop : (⨆ μ : Module.End.Eigenvalues X, Module.End.eigenspace X (μ : ℂ)) = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.mp hX.orthogonalComplement_iSup_eigenspaces_eq_bot'
  constructor
  · apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    exact hX.orthogonalFamily_eigenspaces'.sum_projection_of_mem_iSup (S x)
      (by rw [htop]; exact Submodule.mem_top)
  · rw [← map_sum, ← hS]
    congr 1
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    exact hX.orthogonalFamily_eigenspaces'.sum_projection_of_mem_iSup (S x)
      (by rw [htop]; exact Submodule.mem_top)
