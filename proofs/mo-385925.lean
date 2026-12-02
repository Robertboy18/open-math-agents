import OMAStatements.S_mo_385925

open OMA.S_mo_385925

theorem OMA.solution : type_of% @OMA.S_mo_385925.main := by
  classical
  intro k L _ _ _ h D
  obtain ⟨s, hs⟩ := D.mkQ.exists_rightInverse_of_surjective D.range_mkQ
  have hsec : ∀ q, D.mkQ (s q) = q := LinearMap.congr_fun hs
  have hker (x : L) : D.mkQ x = 0 ↔ x ∈ D := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hdiff (x : L) : x - s (D.mkQ x) ∈ D := by
    apply (hker _).mp
    rw [map_sub, hsec, sub_self]
  let t : L →ₗ[k] L := LinearMap.id - s.comp D.mkQ
  let f : L →ₗ[k] ((L ⧸ D) × D) :=
    D.mkQ.prod (LinearMap.codRestrict D t hdiff)
  let e : L ≃ₗ[k] ((L ⧸ D) × D) :=
    { toLinearMap := f
      invFun := fun p => s p.1 + p.2.val
      left_inv := by
        intro x
        change s (D.mkQ x) + (x - s (D.mkQ x)) = x
        abel
      right_inv := by
        rintro ⟨q, d⟩
        have heq : D.mkQ (s q + (d : L)) = q := by
          rw [map_add, hsec, (hker d).mpr d.property, add_zero]
        apply Prod.ext
        · exact heq
        · apply Subtype.ext
          change s q + (d : L) - s (D.mkQ (s q + (d : L))) = (d : L)
          rw [heq]
          abel }
  have hc (x d : L) (hd : d ∈ D) : ⁅x, d⁆ = 0 := by
    change d ∈ Submodule.span k (Set.range fun p : L × L => ⁅p.1, p.2⁆) at hd
    induction hd using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨p, rfl⟩ := hz
      exact h x p.1 p.2
    | zero => simp
    | add a b _ _ ha hb => rw [lie_add, ha, hb, add_zero]
    | smul r a _ ha => rw [lie_smul, ha, smul_zero]
  refine ⟨s, e, hsec, fun _ => rfl, ?_⟩
  intro x y
  have hxy : ⁅x, y⁆ ∈ D := Submodule.subset_span ⟨(x, y), rfl⟩
  have hz := (hker _).mpr hxy
  refine ⟨hz, ?_⟩
  change ⁅x, y⁆ - s (D.mkQ ⁅x, y⁆) = _
  rw [hz, map_zero, sub_zero]
  have h₁ : ⁅x - s (D.mkQ x), y⁆ = 0 := by
    rw [← lie_skew, hc y _ (hdiff x), neg_zero]
  have h₂ := hc (s (D.mkQ x)) _ (hdiff y)
  rw [sub_lie, sub_eq_zero] at h₁
  rw [lie_sub, sub_eq_zero] at h₂
  exact h₁.trans h₂
