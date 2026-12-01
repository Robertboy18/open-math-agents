import OMAStatements.S_mo_510424

open Finset OMA.S_mo_510424

lemma mo_half_mono (n k : ℕ) (hk : 2 ≤ k) (hh : k ≤ n / 2) :
    n.choose 2 ≤ n.choose k := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma mo_big_choose (n k : ℕ) (hn : 5 ≤ n) (hk : 2 ≤ k) (hj : k + 2 ≤ n) :
    n + 1 < n.choose k := by
  have ht : n + 1 < n.choose 2 := by
    rw [Nat.choose_two_right]
    have h := Nat.mul_le_mul_left n (show 4 ≤ n - 1 by omega)
    omega
  apply lt_of_lt_of_le ht
  by_cases h : k ≤ n / 2
  · exact mo_half_mono _ _ hk h
  · rw [← Nat.choose_symm (show k ≤ n by omega)]
    exact mo_half_mono _ _ (by omega) (by omega)

lemma mo_diag (n i t : ℕ) : n.choose i ≤ (n+t).choose (i+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [Nat.add_succ, Nat.choose_succ_succ]
    omega

lemma mo_part (n : ℕ) : ∃ b : ℕ, 2^n ≤ 2 *
    ∑ i ∈ univ.filter (fun i : Fin (n+1) => i.val % 2 = b), n.choose i.val := by
  classical
  have heq : univ.filter (fun i : Fin (n+1) => ¬ i.val % 2 = 0) =
      univ.filter (fun i : Fin (n+1) => i.val % 2 = 1) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    omega
  have hs : (∑ i ∈ univ.filter (fun i : Fin (n+1) => i.val % 2 = 0), n.choose i.val) +
      (∑ i ∈ univ.filter (fun i : Fin (n+1) => i.val % 2 = 1), n.choose i.val) = 2^n := by
    rw [← heq, sum_filter_add_sum_filter_not, Fin.sum_univ_eq_sum_range (fun i => n.choose i),
      Nat.sum_range_choose]
  by_cases h : 2^n ≤ 2 *
      ∑ i ∈ univ.filter (fun i : Fin (n+1) => i.val % 2 = 0), n.choose i.val
  · exact ⟨0, h⟩
  · exact ⟨1, by omega⟩

lemma mo_mass (n N : ℕ) (hN : N = n+5) (S : Finset (Fin (n+1)))
    (hs : 2^n ≤ 2 * ∑ i ∈ S, n.choose i.val)
    (f : Fin (n+1) → Fin (N+1)) (hf : Function.Injective f)
    (hl : ∀ i ∈ S, n.choose i.val ≤ N.choose (f i).val) :
    (1/128 : ℝ) < mass N (S.image f) := by
  subst N
  have ht : (∑ i ∈ S, n.choose i.val) ≤ ∑ i ∈ S, (n+5).choose (f i).val :=
    sum_le_sum hl
  have h : 2^n ≤ 2 * ∑ i ∈ S, (n+5).choose (f i).val := by omega
  have hh : (2:ℝ)^n ≤ 2 * ∑ i ∈ S, ((n+5).choose (f i).val : ℝ) := by
    exact_mod_cast h
  rw [mass, sum_image hf.injOn, lt_div_iff₀ (by positivity), pow_add]
  linarith [show 0 < (2:ℝ)^n by positivity]

theorem OMA.solution : type_of% @OMA.S_mo_510424.main := by
  classical
  refine ⟨1/128, 2, by norm_num, by norm_num, ?_⟩
  apply Set.infinite_of_forall_exists_gt
  intro a
  let n := a+1
  let N := n+5
  obtain ⟨b, hb⟩ := mo_part n
  let S := univ.filter (fun i : Fin (n+1) => i.val % 2 = b)
  let f : Fin (n+1) → Fin (N+1) := fun i => ⟨i.val+2, by dsimp [N]; omega⟩
  let φ := finRotate (N+1)
  have hv (i : Fin (n+1)) : (φ (f i)).val = i.val+3 := by
    change ((finRotate (N+1)) (f i)).val = _
    rw [coe_finRotate_of_ne_last]
    intro he
    have hh := congrArg Fin.val he
    change i.val + 2 = n + 5 at hh
    omega
  have hf : Function.Injective f := by
    intro i j h
    have hh := congrArg Fin.val h
    change i.val+2 = j.val+2 at hh
    exact Fin.ext (by omega)
  let K := S.image f
  refine ⟨a+1, ?_, by omega⟩
  refine ⟨by omega, N, N+1, by dsimp [N,n]; omega, by omega, φ, K, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro k hk hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    obtain ⟨k, hk, he⟩ := mem_image.mp hj
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    have hh := congrArg Fin.val he
    change (φ (f j)).val = i.val + 2 at hh
    rw [hv] at hh
    have hi' : i.val % 2 = b := (mem_filter.mp hi).2
    have hj' : j.val % 2 = b := (mem_filter.mp hj).2
    omega
  · apply lt_min
    · apply mo_mass n N rfl S hb f hf
      intro i hi
      exact (mo_diag n i.val 2).trans (Nat.choose_le_choose _ (by dsimp [N]; omega))
    · change _ < mass N ((S.image f).image φ)
      rw [image_image]
      apply mo_mass n N rfl S hb (fun i => φ (f i)) (φ.injective.comp hf)
      intro i hi
      rw [hv]
      exact (mo_diag n i.val 3).trans (Nat.choose_le_choose _ (by dsimp [N]; omega))
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    have hv' : (f i).val = i.val + 2 := rfl
    refine ⟨mo_big_choose _ _ (by dsimp [N]; omega) (by rw [hv']; omega)
      (by rw [hv']; dsimp [N]; omega), mo_big_choose _ _ (by dsimp [N]; omega)
      (by rw [hv]; omega) (by rw [hv]; dsimp [N]; omega), ?_, ?_⟩
    · rw [hv, hv']
      push_cast
      rw [abs_lt]
      constructor <;> linarith
    · refine ⟨-1, -1, by norm_num, by norm_num, by norm_num, ?_⟩
      push_cast
      have h₁ : (0:ℝ) ≤ remainder N (f i).val (a+1) (N+1) := by positivity
      have h₂ : (0:ℝ) ≤ remainder N (φ (f i)).val (a+1) (N+1) := by positivity
      linarith
