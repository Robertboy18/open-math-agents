import OMAStatements.S_mo_500073

open Filter Set MeasureTheory
open scoped Topology
open OMA.S_mo_500073

abbrev Line500 := EuclideanSpace ℝ (Fin 1)

lemma convexInv500 (L : Line500 →ᵃ[ℝ] ℝ) (D : Set Line500)
    (hD : Convex ℝ D) (hp : ∀ x ∈ D, 0 < L x) :
    ConvexOn ℝ D (fun x => (L x)⁻¹) := by
  have hi : ConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ => x⁻¹) := by
    simpa using (convexOn_zpow (𝕜 := ℝ) (-1))
  exact (hi.comp_affineMap L).subset hp hD

lemma grow500 {α : Type*} {l : Filter α} {d f : α → ℝ}
    (hd : Tendsto d l (𝓝 0)) (hp : ∀ᶠ x in l, 0 < d x)
    (hf : ∀ᶠ x in l, (d x)⁻¹ ≤ f x) :
    Tendsto (fun x => (f x : EReal)) l (𝓝 ⊤) := by
  have hr : Tendsto d l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hd, hp⟩
  exact EReal.tendsto_coe_nhds_top_iff.2
    (tendsto_atTop_mono' l hf (tendsto_inv_nhdsGT_zero.comp hr))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500073.main) := by
  intro H
  let P : Line500 →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0
  let Q : Line500 →ᵃ[ℝ] ℝ := AffineMap.const ℝ Line500 1 - P.toAffineMap
  have hQ (x : Line500) : Q x = 1 - P x := rfl
  have hP : Continuous P := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous
  have hcQ : Continuous Q := continuous_const.sub hP
  let D : Set Line500 := P ⁻¹' Ioo 0 1
  have hcv : Convex ℝ D := (convex_Ioo (0 : ℝ) 1).linear_preimage P
  have ho : IsOpen D := isOpen_Ioo.preimage hP
  have hb : Bornology.IsBounded D := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx => ?_⟩
    change 0 < x 0 ∧ x 0 < 1 at hx
    simpa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
      abs_of_pos hx.1] using hx.2.le
  let v : Line500 → ℝ := fun x => (P x)⁻¹ + (Q x)⁻¹
  let u : Line500 → ℝ := fun x => v x + 1
  have hv₁ : ConvexOn ℝ D (fun x => (P x)⁻¹) :=
    convexInv500 P.toAffineMap D hcv (fun _ hx => hx.1)
  have hqpos (x : Line500) (hx : x ∈ D) : 0 < Q x := sub_pos.mpr hx.2
  have hv₂ := convexInv500 Q D hcv hqpos
  have hv : ConvexOn ℝ D v := hv₁.add hv₂
  have hu : ConvexOn ℝ D u := hv.add_const 1
  have hboundary : ∀ x ∈ frontier D, lowerEnvelope D u x ≤ lowerEnvelope D v x := by
    intro x hx
    rw [ho.frontier_eq] at hx
    haveI : NeBot (𝓝[D] x) := mem_closure_iff_nhdsWithin_neBot.mp hx.1
    have hcc : closure D ⊆ P ⁻¹' Icc 0 1 :=
      closure_minimal (fun y hy => ⟨hy.1.le, hy.2.le⟩) (isClosed_Icc.preimage hP)
    have hpx : 0 ≤ P x ∧ P x ≤ 1 := hcc hx.1
    have hn : ¬ (0 < P x ∧ P x < 1) := hx.2
    have he : P x = 0 ∨ P x = 1 := by
      rcases hpx.1.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr (hpx.2.eq_of_not_lt (fun h' => hn ⟨h, h'⟩))
    have ht : Tendsto (fun y => (v y : EReal)) (𝓝[D] x) (𝓝 ⊤) := by
      rcases he with he | he
      · apply grow500 (d := P)
        · rw [← he]
          exact hP.continuousAt.continuousWithinAt
        · filter_upwards [self_mem_nhdsWithin] with y hy using hy.1
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact le_add_of_nonneg_right (inv_nonneg.mpr (hqpos y hy).le)
      · apply grow500 (d := Q)
        · have hz : Q x = 0 := by rw [hQ, he, sub_self]
          rw [← hz]
          exact hcQ.continuousAt.continuousWithinAt
        · filter_upwards [self_mem_nhdsWithin] with y hy using hqpos y hy
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact le_add_of_nonneg_left (inv_nonneg.mpr hy.1.le)
    have henv : lowerEnvelope D v x = ⊤ := ht.liminf_eq
    rw [henv]
    exact le_top
  have hm (s : Set Line500) (_ : MeasurableSet s) (_ : s ⊆ D) :
      mongeAmpereMass D v s ≤ mongeAmpereMass D u s := by
    apply measure_mono
    rintro p ⟨x, hx, h⟩
    refine ⟨x, hx, fun y hy => ?_⟩
    dsimp only [u]
    linarith [h y hy]
  let a : Line500 := EuclideanSpace.single 0 (1 / 2)
  have ha : a ∈ D := by
    change 0 < a 0 ∧ a 0 < 1
    norm_num [a, EuclideanSpace.single_apply]
  have hout := H 1 (by decide) D u v ho hb hu hv hboundary hm a ha
  change v a + 1 ≤ v a at hout
  linarith
