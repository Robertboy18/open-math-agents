import OMAStatements.S_mo_69497

theorem OMA.solution : type_of% @OMA.S_mo_69497.main := by
  intro k A _ _ _ ε I
  letI : Module A k := Module.compHom k ε.toRingHom
  have hf (f : k →ₗ[A] A) (c : k) : f c = c • f 1 := by
    have h := f.map_smul (algebraMap k A c) (1 : k)
    change f (ε (algebraMap k A c) * 1) = algebraMap k A c * f 1 at h
    rw [Algebra.smul_def]
    simpa using h
  have hmem (f : k →ₗ[A] A) : f 1 ∈ I := by
    intro a
    have h := f.map_smul a (1 : k)
    change f (ε a * 1) = a * f 1 at h
    rw [mul_one] at h
    exact h.symm.trans (hf f (ε a))
  let g (b : I) : k →ₗ[A] A :=
    { toFun := fun c => c • (b : A)
      map_add' := fun x y => add_smul x y (b : A)
      map_smul' := by
        intro a c
        change (ε a * c) • (b : A) = a * (c • (b : A))
        rw [mul_comm (ε a) c, mul_smul, Algebra.mul_smul_comm, b.property a] }
  refine ⟨{ toFun := fun f => ⟨f 1, hmem f⟩
            invFun := g
            map_add' := by intro f h; apply Subtype.ext; rfl
            map_smul' := by intro c f; apply Subtype.ext; rfl
            left_inv := by
              intro f
              apply LinearMap.ext
              intro c
              exact (hf f c).symm
            right_inv := by
              intro b
              apply Subtype.ext
              exact one_smul k (b : A) }, ?_⟩
  intro f
  rfl
