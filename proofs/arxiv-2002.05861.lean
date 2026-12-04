import OMAStatements.S_arxiv_2002_05861

lemma denominator_eq_sum {l : ℕ} (x : Fin (l + 1) → ℝ) :
    OMA.S_arxiv_2002_05861.denominator x = fun t =>
      ∑ s ∈ (Finset.univ : Finset (Fin (l + 1))).powerset, (∏ i ∈ s, -x i) * t ^ s.card := by
  funext t
  unfold OMA.S_arxiv_2002_05861.denominator
  have h : ∀ i, (1 - x i * t) = 1 + (-x i * t) := fun i => by ring
  simp_rw [h]
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]

lemma denominator_hasDerivAt {l : ℕ} (x : Fin (l + 1) → ℝ) (t : ℝ) :
    HasDerivAt (OMA.S_arxiv_2002_05861.denominator x)
      (∑ s ∈ (Finset.univ : Finset (Fin (l + 1))).powerset,
        (∏ i ∈ s, -x i) * ((s.card : ℝ) * t ^ (s.card - 1))) t := by
  rw [denominator_eq_sum]
  exact HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (l + 1))).powerset)
    (A := fun s t => (∏ i ∈ s, -x i) * t ^ s.card)
    (A' := fun s => (∏ i ∈ s, -x i) * ((s.card : ℝ) * t ^ (s.card - 1))) (x := t)
    (fun s _ => (hasDerivAt_pow s.card t).const_mul _)

lemma t_mul_deriv {l : ℕ} (x : Fin (l + 1) → ℝ) (t : ℝ) :
    t * (∑ s ∈ (Finset.univ : Finset (Fin (l + 1))).powerset,
        (∏ i ∈ s, -x i) * ((s.card : ℝ) * t ^ (s.card - 1))) =
      ∑ s ∈ (Finset.univ : Finset (Fin (l + 1))).powerset,
        (s.card : ℝ) * ((∏ i ∈ s, -x i) * t ^ s.card) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases Nat.eq_zero_or_pos s.card with h | h
  · simp [h]
  · obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_05861.main := by
  intro l x t _ ht hD
  set D' := ∑ s ∈ (Finset.univ : Finset (Fin (l + 1))).powerset,
        (∏ i ∈ s, -x i) * ((s.card : ℝ) * t ^ (s.card - 1)) with hD'
  have hd := denominator_hasDerivAt x t
  have hp : HasDerivAt (OMA.S_arxiv_2002_05861.parameter x)
      (((-1) * OMA.S_arxiv_2002_05861.denominator x t - (-t) * D') /
        (OMA.S_arxiv_2002_05861.denominator x t) ^ 2) t := by
    exact ((hasDerivAt_id' t).neg).div hd hD
  rw [hp.deriv]
  have key : -((OMA.S_arxiv_2002_05861.parameter x t / t) ^ 2)⁻¹ *
      (((-1) * OMA.S_arxiv_2002_05861.denominator x t - (-t) * D') /
        (OMA.S_arxiv_2002_05861.denominator x t) ^ 2) =
      OMA.S_arxiv_2002_05861.denominator x t - t * D' := by
    unfold OMA.S_arxiv_2002_05861.parameter
    field_simp
    ring
  rw [key, hD', t_mul_deriv]
  conv_lhs => rw [show OMA.S_arxiv_2002_05861.denominator x t =
    ∑ s ∈ (Finset.univ : Finset (Fin (l + 1))).powerset, (∏ i ∈ s, -x i) * t ^ s.card from
      congrFun (denominator_eq_sum x) t]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring
