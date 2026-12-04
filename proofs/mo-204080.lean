import OMAStatements.S_mo_204080

noncomputable def mo204080F : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))

lemma mo204080F_apply (x : ℝ × ℝ) : mo204080F x = (x.1, -x.2) := rfl

noncomputable def mo204080R : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (0 : ℝ × ℝ →L[ℝ] ℝ).prod ((-(1/2 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ)

lemma mo204080R_apply (x : ℝ × ℝ) : mo204080R x = (0, -(1/2) * x.1) := rfl

noncomputable def mo204080B : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun a b => (a.2 * b.2, a.1 * b.1))
    (by intros; ext <;> simp <;> ring)
    (by intros; ext <;> simp <;> ring)
    (by intros; ext <;> simp <;> ring)
    (by intros; ext <;> simp <;> ring)

noncomputable def mo204080T : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : ((ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) ≃ₗ[ℝ] _).toLinearMap ∘ₗ mo204080B)

lemma mo204080T_apply (a b : ℝ × ℝ) : mo204080T a b = (a.2 * b.2, a.1 * b.1) := rfl

theorem OMA.solution : type_of% @OMA.S_mo_204080.main := by
  refine ⟨mo204080F, fun _ => (1, 0), fun _ => mo204080R, fun _ => mo204080T,
    ?_, ?_, mo204080F.contDiff, contDiff_const, contDiff_const, contDiff_const,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [mo204080F_apply]
  · simp [mo204080F_apply]
  · intro x
    simp [OMA.S_mo_204080.pullVector, mo204080F_apply]
  · intro x a b
    simp only [mo204080T_apply]
    ext <;> simp <;> ring
  · intro x a
    simp only [OMA.S_mo_204080.pullOne, mo204080F_apply, mo204080R_apply, mo204080T_apply]
    ext <;> simp <;> ring
  · intro x
    refine ⟨(1, 0), ?_⟩
    simp only [OMA.S_mo_204080.pullOne, mo204080F_apply, mo204080R_apply]
    intro h
    have h2 := congrArg Prod.snd h
    norm_num at h2
  · rintro ⟨Q, hQ⟩
    have h := hQ 0 (0, 1) (0, 1)
    have hf : mo204080F ((0 : ℝ), (1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) := by
      simp [mo204080F_apply]
    have hf0 : mo204080F 0 = 0 := map_zero _
    simp only [OMA.S_mo_204080.pullTwo, hf, hf0, map_neg, ContinuousLinearMap.neg_apply,
      neg_neg, mo204080T_apply] at h
    have h1 := congrArg Prod.fst h
    simp [mo204080F_apply] at h1
