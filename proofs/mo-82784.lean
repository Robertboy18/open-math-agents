import OMAStatements.S_mo_82784


open OMA.S_mo_82784

namespace MO82784D

def fz (k : ℤ) : ℤ := if k ≤ 0 then k else k - 1

lemma fz_lip (x y : ℤ) : |fz x - fz y| ≤ |x - y| := by
  unfold fz
  split_ifs <;> rw [abs_le] <;> constructor <;>
    rcases abs_cases (x - y) with h | h <;> omega

lemma fz_back (x y : ℤ) : |x - y| ≤ |fz x - fz y| + 1 := by
  unfold fz
  split_ifs <;> rcases abs_cases (x - y) with h | h <;>
    rcases abs_cases (fz x - fz y) with h' | h' <;> unfold fz at h' <;> split_ifs at h' <;> omega

lemma fz_two (y : ℤ) (hy : y ≠ 2) : fz y ≠ 1 := by
  unfold fz; split_ifs <;> omega

lemma fz_surj (y : ℤ) : ∃ x, fz x = y := by
  refine ⟨if y ≤ 0 then y else y + 1, ?_⟩
  unfold fz; split_ifs <;> omega

lemma int_one_le (a b : ℤ) (h : a ≠ b) : (1:ℝ) ≤ |(a:ℝ) - b| := by
  rw [← Int.cast_sub, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)

lemma lip_real (x y : ℤ) : |(fz x : ℝ) - fz y| ≤ |(x:ℝ) - y| := by
  rw [← Int.cast_sub, ← Int.cast_abs, ← Int.cast_sub, ← Int.cast_abs]
  exact_mod_cast fz_lip x y

lemma back_real (x y : ℤ) : |(x:ℝ) - y| ≤ |(fz x : ℝ) - fz y| + 1 := by
  rw [← Int.cast_sub, ← Int.cast_abs, ← Int.cast_sub, ← Int.cast_abs]
  exact_mod_cast fz_back x y

noncomputable def dl (x y : ℤ) : ℝ := |(x:ℝ) - y|

noncomputable def eT (n : ℕ) (x y : ℤ) : ℝ := if x = y then 0 else 1 / ((n:ℝ) + 2)

noncomputable def dq (n : ℕ) (x y : ℤ) : ℝ := max |(fz x : ℝ) - fz y| (eT n x y)

lemma pos_n (n : ℕ) : (0:ℝ) < 1 / ((n:ℝ) + 2) := by positivity

lemma le_half (n : ℕ) : 1 / ((n:ℝ) + 2) ≤ 1 / 2 := by
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

lemma eT_nonneg (n : ℕ) (x y : ℤ) : 0 ≤ eT n x y := by
  unfold eT; split_ifs
  · exact le_rfl
  · exact (pos_n n).le

lemma eT_le (n : ℕ) (x y : ℤ) : eT n x y ≤ 1 / ((n:ℝ) + 2) := by
  unfold eT; split_ifs
  · exact (pos_n n).le
  · exact le_rfl

lemma eT_self (n : ℕ) (x : ℤ) : eT n x x = 0 := by simp [eT]

lemma eT_ne (n : ℕ) {x y : ℤ} (h : x ≠ y) : eT n x y = 1 / ((n:ℝ) + 2) := by
  simp [eT, h]

lemma dq_nonneg (n : ℕ) (x y : ℤ) : 0 ≤ dq n x y :=
  le_trans (abs_nonneg _) (le_max_left _ _)

lemma dq_ge (n : ℕ) {x y : ℤ} (h : x ≠ y) : 1 / ((n:ℝ) + 2) ≤ dq n x y := by
  rw [← eT_ne n h]; exact le_max_right _ _

lemma dq_step (n : ℕ) (a b : ℤ) (h : b = a + 1 ∨ a = b + 1) : dq n a b ≤ 1 := by
  apply max_le
  · refine le_trans (lip_real a b) ?_
    rcases h with h | h <;> subst h <;> push_cast <;> norm_num
  · exact le_trans (eT_le n a b) (le_trans (le_half n) (by norm_num))

lemma dl_metric : IsMetric dl := by
  refine ⟨fun x y => ?_, fun x y => abs_sub_comm _ _, fun x y z => abs_sub_le _ _ _⟩
  simp [dl, sub_eq_zero]

lemma dq_metric (n : ℕ) : IsMetric (dq n) := by
  refine ⟨fun x y => ⟨fun h => ?_, fun h => ?_⟩, fun x y => ?_, fun x y z => ?_⟩
  · by_contra hxy
    have := dq_ge n hxy
    linarith [pos_n n]
  · subst h; simp [dq, eT_self]
  · unfold dq; rw [abs_sub_comm]
    by_cases h : x = y
    · subst h; rfl
    · rw [eT_ne n h, eT_ne n (Ne.symm h)]
  · apply max_le
    · exact le_trans (abs_sub_le _ _ _) (add_le_add (le_max_left _ _) (le_max_left _ _))
    · have key : eT n x z ≤ eT n x y + eT n y z := by
        by_cases hxz : x = z
        · subst hxz; rw [eT_self]; exact add_nonneg (eT_nonneg _ _ _) (eT_nonneg _ _ _)
        · by_cases hxy : x = y
          · subst hxy; rw [eT_self, zero_add]
          · rw [eT_ne n hxz, eT_ne n hxy]; linarith [eT_nonneg n y z]
      exact le_trans key (add_le_add (le_max_right _ _) (le_max_right _ _))

lemma fin_ball (x : ℤ) (r : ℝ) : {y : ℤ | |(x:ℝ) - y| ≤ r}.Finite := by
  apply (Set.finite_Icc (x - ⌈r⌉) (x + ⌈r⌉)).subset
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy
  rw [abs_le] at hy
  have hc := Int.le_ceil r
  constructor
  · have : ((x - ⌈r⌉ : ℤ) : ℝ) ≤ y := by push_cast; linarith
    exact_mod_cast this
  · have : (y : ℝ) ≤ ((x + ⌈r⌉ : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

lemma dl_lf : LocallyFinite dl := fun x r => fin_ball x r

lemma dq_lf (n : ℕ) : LocallyFinite (dq n) := by
  intro x r
  apply (fin_ball x (r + 1)).subset
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy ⊢
  have h1 : |(fz x : ℝ) - fz y| ≤ r := le_trans (le_max_left _ _) hy
  linarith [back_real x y]

lemma rad_dl (x : ℤ) : rad dl x = 1 := by
  have : {r : ℝ | ∃ y, y ≠ x ∧ dl x y ≤ r} = Set.Ici 1 := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · rintro ⟨y, hy, hr⟩
      exact le_trans (int_one_le x y (Ne.symm hy)) hr
    · intro hr
      refine ⟨x + 1, by omega, ?_⟩
      simp only [dl]; push_cast; norm_num; exact hr
  unfold rad; rw [this, csInf_Ici]

lemma bdd_dq (n : ℕ) (x : ℤ) : BddBelow {r : ℝ | ∃ y, y ≠ x ∧ dq n x y ≤ r} := by
  refine ⟨0, ?_⟩
  rintro r ⟨y, _, hr⟩
  exact le_trans (dq_nonneg _ _ _) hr

lemma one_mem (n : ℕ) (x : ℤ) : (1:ℝ) ∈ {r : ℝ | ∃ y, y ≠ x ∧ dq n x y ≤ r} := by
  refine ⟨x + 1, by omega, dq_step n _ _ (Or.inl rfl)⟩

lemma rad_dq_le (n : ℕ) (x : ℤ) : rad (dq n) x ≤ 1 := by
  unfold rad
  exact csInf_le (bdd_dq n x) (one_mem n x)

lemma rad_dq_ge (n : ℕ) (x : ℤ) : 1 / ((n:ℝ) + 2) ≤ rad (dq n) x := by
  unfold rad
  refine le_csInf ⟨1, one_mem n x⟩ ?_
  rintro r ⟨y, hy, hr⟩
  exact le_trans (dq_ge n (Ne.symm hy)) hr

lemma rad_dq_zero (n : ℕ) : rad (dq n) 0 ≤ 1 / ((n:ℝ) + 2) := by
  unfold rad
  have hm : 1 / ((n:ℝ) + 2) ∈ {r : ℝ | ∃ y, y ≠ (0:ℤ) ∧ dq n 0 y ≤ r} := by
    refine ⟨1, by omega, ?_⟩
    apply max_le
    · simp [fz]; positivity
    · exact eT_le n 0 1
  exact csInf_le (bdd_dq n 0) hm

lemma rad_dq_two (n : ℕ) : 1 ≤ rad (dq n) 2 := by
  unfold rad
  refine le_csInf ⟨1, one_mem n 2⟩ ?_
  rintro r ⟨y, hy, hr⟩
  refine le_trans ?_ (le_trans (le_max_left _ _) hr)
  have h2 : fz 2 = 1 := by simp [fz]
  rw [h2]
  have := int_one_le 1 (fz y) (Ne.symm (fz_two y hy))
  simpa using this

lemma chains_of (ds dd : ℤ → ℤ → ℝ) (δ : ℝ)
    (hs : ∀ a b : ℤ, b = a + 1 ∨ a = b + 1 → ds a b ≤ 1)
    (hr : ∀ z, 1 ≤ rad dd z + δ) : Chains ds dd δ := by
  intro x y
  rcases le_or_gt x y with hxy | hxy
  · refine ⟨(y - x).toNat, fun i => x + (i:ℤ), by simp, by simp; omega, ?_⟩
    intro i _
    exact le_trans (hs _ _ (Or.inr (by push_cast; ring))) (le_min (hr _) (hr _))
  · refine ⟨(x - y).toNat, fun i => x - (i:ℤ), by simp, by simp; omega, ?_⟩
    intro i _
    exact le_trans (hs _ _ (Or.inl (by push_cast; ring))) (le_min (hr _) (hr _))

lemma hr_all (n : ℕ) (z : ℤ) : 1 ≤ rad (dq n) z + (1 - 1 / ((n:ℝ) + 2)) := by
  linarith [rad_dq_ge n z]

lemma dq_dc (n : ℕ) : DeltaConnected (dq n) (1 - 1 / ((n:ℝ) + 2)) := by
  refine ⟨?_, fun x y => ?_, fun δ' _ h => ?_, ?_⟩
  · linarith [le_half n]
  · rw [abs_sub_le_iff]
    constructor <;> linarith [rad_dq_le n x, rad_dq_le n y, rad_dq_ge n x, rad_dq_ge n y]
  · have := h 2 0
    have := le_abs_self (rad (dq n) 2 - rad (dq n) 0)
    linarith [rad_dq_two n, rad_dq_zero n]
  · exact chains_of _ _ _ (dq_step n) (hr_all n)

lemma dl_chains (n : ℕ) : Chains dl (dq n) (1 - 1 / ((n:ℝ) + 2)) := by
  refine chains_of _ _ _ ?_ (hr_all n)
  intro a b h
  rcases h with h | h <;> subst h <;> simp [dl]

lemma gh : GHTendsto dq dl := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn => ⟨fun x y => y = fz x, fun x => ⟨fz x, rfl⟩,
    fun y => (fz_surj y).imp fun _ h => h.symm, ?_⟩⟩
  rintro x y x' y' rfl rfl
  have he0 := eT_nonneg n x x'
  have he1 := eT_le n x x'
  have hnN : 1 / ((n:ℝ) + 2) ≤ 1 / ((N:ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : (N:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have ha : 0 ≤ |(fz x : ℝ) - fz x'| := abs_nonneg _
  have h1 := le_max_left |(fz x : ℝ) - fz x'| (eT n x x')
  have h2 : max |(fz x : ℝ) - fz x'| (eT n x x') ≤ |(fz x : ℝ) - fz x'| + eT n x x' :=
    max_le (by linarith) (by linarith)
  simp only [dq, dl]
  rw [abs_le]; constructor <;> linarith

end MO82784D

open MO82784D

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82784.main) := by
  intro h
  obtain ⟨δ, hδ, hD⟩ := h ℤ dq dl (fun n => 1 - 1 / ((n:ℝ) + 2)) dq_metric dl_metric dq_lf dl_lf
    dq_dc dl_chains gh
  have h1 : δ ≤ 0 := hD.2.2.1 0 le_rfl (fun x y => by rw [rad_dl, rad_dl]; simp)
  have h2 : (1 / 2 : ℝ) ≤ δ := ge_of_tendsto' hδ (fun n => by linarith [le_half n])
  linarith
