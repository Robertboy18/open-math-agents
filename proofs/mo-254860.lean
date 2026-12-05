import OMAStatements.S_mo_254860

theorem OMA.solution : type_of% @OMA.S_mo_254860.main := by
  intro G K _ _ A χ _ b hb heig
  let f : K →ₗ[K] K := b • LinearMap.id
  have hf (x : K) : f x = b * x := rfl
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro x y h
    exact mul_left_cancel₀ hb (show b * x = b * y from h)
  · intro y
    exact ⟨b⁻¹ * y, by simp [hf, ← mul_assoc, hb]⟩
  · intro g x
    simp only [hf, A.act_mulK, heig]
    ring
