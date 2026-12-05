import OMAStatements.S_mo_128968

private lemma basis_image_range {R V : Type} [CommRing R] [AddCommGroup V]
    [Module R V] {ι : Type} (b : Module.Basis ι R V) (f : V →ₗ[R] R) :
    f.range = Ideal.span (Set.range (fun i => f (b i))) := by
  calc
    f.range = Submodule.map f ⊤ := by simp
    _ = Submodule.map f (Submodule.span R (Set.range b)) := by rw [b.span_eq]
    _ = Submodule.span R (f '' Set.range b) := Submodule.map_span _ _
    _ = Ideal.span (Set.range (fun i => f (b i))) := by
      apply congrArg (Submodule.span R)
      ext x
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨b i, ⟨i, rfl⟩, rfl⟩

private lemma trivialization_le {R V D : Type} [CommRing R] [AddCommGroup V]
    [Module R V] [AddCommGroup D] [Module R D] (E : V →ₗ[R] D)
    (t u : D ≃ₗ[R] R) :
    (t.toLinearMap.comp E).range ≤ (u.toLinearMap.comp E).range := by
  rintro _ ⟨v, rfl⟩
  change t (E v) ∈ (u.toLinearMap.comp E).range
  have h : t (E v) = t (u.symm 1) • u (E v) := by
    calc
      t (E v) = t (u.symm (u (E v) • (1 : R))) := by simp
      _ = u (E v) • t (u.symm 1) := by rw [map_smul, map_smul]
      _ = t (u.symm 1) • u (E v) := mul_comm _ _
  rw [h]
  exact Submodule.smul_mem _ _ ⟨v, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_128968.main := by
  intro R _ V D _ _ _ _ ι κ b c E t u
  have ht := basis_image_range b (t.toLinearMap.comp E)
  have hu := basis_image_range c (u.toLinearMap.comp E)
  have h := le_antisymm (trivialization_le E t u) (trivialization_le E u t)
  exact ⟨ht, h, ht.symm.trans (h.trans hu)⟩
