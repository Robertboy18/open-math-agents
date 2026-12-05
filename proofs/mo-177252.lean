import OMAStatements.S_mo_177252

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_177252.main := by
  intro H F hF X Y u v h p
  have hc : H.map u.left.op ≫ H.map v.left.op = 𝟙 (H.obj (Opposite.op Y.left)) := by
    rw [← H.map_comp]
    change H.map (v.left ≫ u.left).op = _
    rw [h]
    exact H.map_id _
  apply le_antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.mp hy
    exact ⟨AddMonoidHom.mem_range.mpr ⟨x, rfl⟩, hF u p x hx⟩
  · intro y hy
    obtain ⟨hr, hf⟩ := hy
    obtain ⟨x, rfl⟩ := AddMonoidHom.mem_range.mp hr
    apply AddSubgroup.mem_map.mpr
    refine ⟨x, ?_, rfl⟩
    have hx := hF v p _ hf
    change (H.map u.left.op ≫ H.map v.left.op) x ∈ F Y p at hx
    rw [hc] at hx
    exact hx
