import OMAStatements.S_mo_104837

namespace OMA.D_mo_104837

open Filter Topology

/-- Truncated identity on `ℕ`. -/
noncomputable def G (k n : ℕ) : ℝ := if n ≤ k then (n : ℝ) else 0

/-- The functions of the family `A`, extended by `0` at infinity. -/
noncomputable def F (k : ℕ) (p : OnePoint ℕ) : ℝ := p.elim 0 (G k)

/-- The unbounded pointwise limit. -/
noncomputable def U (p : OnePoint ℕ) : ℝ := p.elim 0 (fun n => (n : ℝ))

lemma F_coe (k n : ℕ) : F k (n : OnePoint ℕ) = G k n := rfl

lemma F_infty (k : ℕ) : F k OnePoint.infty = 0 := rfl

lemma U_coe (n : ℕ) : U (n : OnePoint ℕ) = (n : ℝ) := rfl

lemma G_eq_zero {k n : ℕ} (h : k < n) : G k n = 0 := by
  simp [G, not_le.mpr h]

lemma G_mem (k n : ℕ) : G k n ∈ ({0, (n : ℝ)} : Set ℝ) := by
  unfold G; split_ifs <;> simp

lemma G_abs_le (k n : ℕ) : ‖G k n‖ ≤ (n : ℝ) := by
  unfold G; split_ifs <;> simp

lemma F_continuous (k : ℕ) : Continuous (F k) := by
  rw [OnePoint.continuous_iff_from_nat]
  simp only [F_coe, F_infty]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop k] with n hn
  exact (G_eq_zero hn).symm

lemma U_mem_closure : U ∈ closure (Set.range F) := by
  refine mem_closure_of_tendsto (f := F) (b := atTop) ?_ (Eventually.of_forall fun k => ⟨k, rfl⟩)
  rw [tendsto_pi_nhds]
  intro p
  induction p using OnePoint.rec with
  | infty => exact tendsto_const_nhds
  | coe n =>
    simp only [F_coe, U_coe]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    simp [G, hk]

/-- If no value is taken frequently, the sequence tends to infinity. -/
lemma eventually_ge_of_forall (y : ℕ → ℕ) (h : ∀ c, ∀ᶠ n in atTop, y n ≠ c) :
    ∀ M, ∀ᶠ n in atTop, M ≤ y n := by
  intro M
  induction M with
  | zero => exact Eventually.of_forall fun n => Nat.zero_le _
  | succ M ih =>
    filter_upwards [ih, h M] with n h1 h2
    omega

lemma condB (a y : ℕ → ℕ) (L R : ℕ → ℝ) (δ γ : ℝ)
    (hL : ∀ m, Tendsto (fun n => G (a m) (y n)) atTop (𝓝 (L m)))
    (hδ : Tendsto L atTop (𝓝 δ))
    (hR : ∀ n, Tendsto (fun m => G (a m) (y n)) atTop (𝓝 (R n)))
    (hγ : Tendsto R atTop (𝓝 γ)) : δ = γ := by
  by_cases hc : ∃ c, ∃ᶠ n in atTop, y n = c
  · obtain ⟨c, hc⟩ := hc
    have hLm : ∀ m, L m = G (a m) c := by
      intro m
      refine tendsto_nhds_unique_of_frequently_eq (hL m) tendsto_const_nhds ?_
      exact hc.mono fun n hn => by rw [hn]
    have hδ' : Tendsto (fun m => G (a m) c) atTop (𝓝 δ) := by
      exact Tendsto.congr hLm hδ
    have hRn : ∃ᶠ n in atTop, R n = δ := by
      refine hc.mono fun n hn => ?_
      have := hR n
      rw [hn] at this
      exact tendsto_nhds_unique this hδ'
    exact (tendsto_nhds_unique_of_frequently_eq hγ tendsto_const_nhds hRn).symm
  · simp only [not_exists, not_frequently] at hc
    have hge := eventually_ge_of_forall y fun c => (hc c).mono fun n hn => hn
    have hLm : ∀ m, L m = 0 := by
      intro m
      refine tendsto_nhds_unique (hL m) (tendsto_const_nhds.congr' ?_)
      filter_upwards [hge (a m + 1)] with n hn
      exact (G_eq_zero (by omega)).symm
    have hδ0 : δ = 0 := by
      have : L = fun _ => (0 : ℝ) := funext hLm
      rw [this] at hδ
      exact tendsto_nhds_unique hδ tendsto_const_nhds
    have hRmem : ∀ n, R n = 0 ∨ R n = (y n : ℝ) := by
      intro n
      have hcl : IsClosed ({0, (y n : ℝ)} : Set ℝ) := (Set.toFinite _).isClosed
      have := hcl.mem_of_tendsto (hR n) (Eventually.of_forall fun m => G_mem (a m) (y n))
      simpa using this
    rw [hδ0]
    by_contra hγ0
    have h1 : ∀ᶠ n in atTop, R n ≠ 0 := hγ.eventually_ne (Ne.symm hγ0)
    have h2 : ∀ᶠ n in atTop, R n < γ + 1 := hγ.eventually (gt_mem_nhds (by linarith))
    have h3 : ∀ᶠ n in atTop, ⌈γ + 1⌉₊ ≤ y n := hge _
    obtain ⟨n, hn1, hn2, hn3⟩ := (h1.and (h2.and h3)).exists
    have hRy : R n = (y n : ℝ) := (hRmem n).resolve_left hn1
    have : γ + 1 ≤ (y n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn3)
    linarith

end OMA.D_mo_104837

open OMA.D_mo_104837

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_104837.main) := by
  intro h
  obtain ⟨C, hC⟩ := h ℝ (OnePoint ℕ) (Set.range ((↑) : ℕ → OnePoint ℕ)) (Set.range F)
    OnePoint.denseRange_coe ⟨F 0, 0, rfl⟩
    (by rintro f ⟨k, rfl⟩; exact F_continuous k)
    (by
      intro p
      induction p using OnePoint.rec with
      | infty => exact ⟨0, by rintro f ⟨k, rfl⟩; simp [F_infty]⟩
      | coe n => exact ⟨n, by rintro f ⟨k, rfl⟩; rw [F_coe]; exact G_abs_le k n⟩)
    (by
      intro f x hf hx L R δ γ hL hδ hR hγ
      choose a ha using hf
      choose y hy using hx
      have hfx : ∀ m n, f m (x n) = G (a m) (y n) := by
        intro m n; rw [← ha m, ← hy n, F_coe]
      simp only [hfx] at hL hR
      exact condB a y L R δ γ hL hδ hR hγ)
    U U_mem_closure
  have := hC ((⌈C⌉₊ + 1 : ℕ) : OnePoint ℕ)
  rw [U_coe, Real.norm_natCast] at this
  have h2 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  push_cast at this
  linarith
