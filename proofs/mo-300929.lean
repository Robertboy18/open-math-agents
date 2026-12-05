import OMAStatements.S_mo_300929

lemma OMA.aux_sub (K : Type) [CommRing K] :
    Subsingleton (Localization.Away (2 : ℤ) →+* K) :=
  ⟨fun _ _ => IsLocalization.ringHom_ext (Submonoid.powers (2 : ℤ)) (RingHom.ext_int _ _)⟩

lemma OMA.aux_lift (K : Type) [CommRing K] (g : ℤ →+* K) (h : IsUnit (g 2)) :
    Nonempty (Localization.Away (2 : ℤ) →+* K) :=
  ⟨IsLocalization.Away.lift (2 : ℤ) (g := g) h⟩

lemma OMA.aux_unit (K : Type) [CommRing K] (g : ℤ →+* K)
    (f : Localization.Away (2 : ℤ) →+* K) : IsUnit (g 2) := by
  have h := (IsLocalization.Away.algebraMap_isUnit (2 : ℤ)
    (S := Localization.Away (2 : ℤ))).map f
  have e : f.comp (algebraMap ℤ (Localization.Away (2 : ℤ))) = g := RingHom.ext_int _ _
  rw [← e]
  exact h

lemma OMA.aux_two_mem : (2 : ℤ) ∈ RingHom.ker (Int.castRingHom (ZMod 2)) := by
  rw [RingHom.mem_ker]; decide

lemma OMA.aux_two_not_mem : (2 : ℤ) ∉ RingHom.ker (Int.castRingHom (ZMod 3)) := by
  rw [RingHom.mem_ker]; decide

theorem OMA.solution : type_of% @OMA.S_mo_300929.main := by
  intro A m₂ m₃
  have hm2 : m₂.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (ZMod.intCast_surjective)
  have hm3 : m₃.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (ZMod.intCast_surjective)
  refine ⟨inferInstanceAs (Algebra.FiniteType ℤ (Localization.Away (2 : ℤ))), hm2, hm3,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h2 : (2 : ℤ) ∈ m₂ := OMA.aux_two_mem
    rw [h] at h2
    exact OMA.aux_two_not_mem h2
  · intro K _
    refine ⟨OMA.aux_sub K, ?_, ?_⟩
    · rintro ⟨f⟩
      have h := OMA.aux_unit K (Int.castRingHom K) f
      simpa using h.ne_zero
    · intro h
      exact OMA.aux_lift K (Int.castRingHom K) (by simpa using (Ne.isUnit h))
  · exact OMA.aux_lift ℂ (Int.castRingHom ℂ) (by simp)
  · refine ⟨fun f => ?_⟩
    have h := OMA.aux_unit _ (Ideal.Quotient.mk m₂) f
    have hz : Ideal.Quotient.mk m₂ 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.2 OMA.aux_two_mem
    rw [hz] at h
    have : Nontrivial (ℤ ⧸ m₂) := Ideal.Quotient.nontrivial_iff.2 hm2.ne_top
    exact not_isUnit_zero h
  · refine OMA.aux_lift _ (Ideal.Quotient.mk m₃) ?_
    have e : Ideal.Quotient.mk m₃ 2 * Ideal.Quotient.mk m₃ 2 = 1 := by
      rw [← map_mul, ← map_one (Ideal.Quotient.mk m₃), Ideal.Quotient.eq, RingHom.mem_ker]
      decide
    exact IsUnit.of_mul_eq_one _ e
