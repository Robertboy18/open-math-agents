import OMAStatements.S_mo_89496

open scoped lp InnerProductSpace
open OMA.S_mo_89496 Submodule Filter

lemma posHilb {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (b : HilbertBasis ι ℝ E) (a : ι → ℝ)
    (hT : IsSelfAdjoint T) (ha : ∀ i, T (b i) = a i • b i) :
    (span ℝ (b '' {i | 0 < a i})).topologicalClosure = positiveSpace T := by
  classical
  let S := span ℝ (b '' {i | 0 < a i})
  let K := fun t : {r : ℝ // 0 < r} =>
    LinearMap.ker (T.toLinearMap - (t : ℝ) • LinearMap.id)
  change S.topologicalClosure = (⨆ t, K t).topologicalClosure
  apply le_antisymm
  · apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    apply (le_iSup K ⟨a i, hi⟩ : K ⟨a i, hi⟩ ≤ _)
    change T (b i) - a i • b i = 0
    rw [ha, sub_self]
  · apply Submodule.topologicalClosure_minimal
    · apply iSup_le
      intro t x hx
      change T x - (t : ℝ) • x = 0 at hx
      have htx := sub_eq_zero.mp hx
      apply mem_closure_of_tendsto (b.hasSum_repr x)
      apply Eventually.of_forall
      intro s
      apply S.sum_mem
      intro i _
      by_cases hi : 0 < a i
      · exact S.smul_mem _ (subset_span ⟨i, hi, rfl⟩)
      · have h := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT).apply_clm (b i) x
        rw [ha, htx, real_inner_smul_left, real_inner_smul_right] at h
        have hn : a i - (t : ℝ) ≠ 0 := by have := t.property; linarith
        have hz : (a i - (t : ℝ)) * ⟪b i, x⟫_ℝ = 0 := by linarith only [h]
        rw [b.repr_apply_apply, (mul_eq_zero.mp hz).resolve_left hn, zero_smul]
        exact S.zero_mem
    · exact S.isClosed_topologicalClosure

lemma geomLp : Memℓp (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
  apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr
  have hs := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ) ^ 2)
    (by norm_num : (1 / 2 : ℝ) ^ 2 < 1)
  apply hs.congr
  intro n
  rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

lemma spanDifferent :
    ∃ (ι κ : Type) (b : HilbertBasis ι ℝ ℓ²(ℕ, ℝ)) (b' : HilbertBasis κ ℝ ℓ²(ℕ, ℝ)),
      span ℝ (Set.range b) ≠ span ℝ (Set.range b') := by
  classical
  let b : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  have hb (i : ℕ) : b i = lp.single 2 i (1 : ℝ) := by
    rw [← b.repr_symm_single i]
    rfl
  have hf {x : ℓ²(ℕ, ℝ)} (hx : x ∈ span ℝ (Set.range b)) :
      ∃ N : ℕ, ∀ n > N, x n = 0 := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine ⟨i, fun n hn => ?_⟩
      rw [hb, lp.single_apply, Pi.single_eq_of_ne hn.ne']
    | zero => exact ⟨0, fun _ _ => rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨M, hM⟩ := hx
      obtain ⟨N, hN⟩ := hy
      refine ⟨max M N, fun n hn => ?_⟩
      change x n + y n = 0
      rw [hM n (lt_of_le_of_lt (le_max_left _ _) hn), hN n (lt_of_le_of_lt (le_max_right _ _) hn), add_zero]
    | smul c x _ hx =>
      obtain ⟨N, hN⟩ := hx
      refine ⟨N, fun n hn => ?_⟩
      change c * x n = 0
      rw [hN n hn, mul_zero]
  let w : ℓ²(ℕ, ℝ) := ⟨_, geomLp⟩
  have hw (n : ℕ) : w n ≠ 0 := by
    change (1 / 2 : ℝ) ^ n ≠ 0
    positivity
  have hw0 : w ≠ 0 := fun h => hw 0 (by rw [h]; rfl)
  let v := ‖w‖⁻¹ • w
  have hv (n : ℕ) : v n ≠ 0 := mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hw0)) (hw n)
  let U := (ℝ ∙ (b 0 - v))ᗮ.reflection
  have hu : U (b 0) = v := Submodule.reflection_sub ((b.orthonormal.norm_eq_one 0).trans
    (norm_smul_inv_norm (𝕜 := ℝ) hw0).symm)
  let b' : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := HilbertBasis.ofRepr U.symm
  have he : b' 0 = v := by
    rw [← b'.repr_symm_single, ← hu, hb]
    rfl
  refine ⟨ℕ, ℕ, b, b', ?_⟩
  intro h
  have hmem : v ∈ span ℝ (Set.range b) := by
    rw [h]
    exact subset_span ⟨0, he⟩
  obtain ⟨N, hN⟩ := hf hmem
  exact hv (N + 1) (hN _ (Nat.lt_succ_self N))

theorem OMA.solution : type_of% @OMA.S_mo_89496.main := by
  exact ⟨fun _ _ _ _ _ T b a => posHilb T b a, spanDifferent⟩
