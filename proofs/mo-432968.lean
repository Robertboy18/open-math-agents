import OMAStatements.S_mo_432968
import Mathlib

open Finset OMA.S_mo_432968 in
lemma OMA.key432968 {n : ℕ} (d : Fin n → ℕ) (f : Finset (Fin n) → ℝ) (C S : ℝ) (g : Fin n → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hd : ∀ i, 0 < d i) (hSpos : 0 < S) (hS : ∑ i, (d i : ℝ) = S)
    (hf : ∀ s, f s ≤ C + ∑ i ∈ s, g i) :
    ∀ (q : ℕ) (s : Finset (Fin n)), expected d f q s ≤ C + ∑ i ∈ s, g i * (1 - (d i : ℝ) / S) ^ q := by
  have hdS : ∀ i, (d i : ℝ) ≤ S := by
    intro i
    rw [← hS]
    exact Finset.single_le_sum (f := fun i => (d i : ℝ)) (fun j _ => by positivity) (Finset.mem_univ i)
  have hρ : ∀ i, 0 ≤ 1 - (d i : ℝ) / S := by
    intro i
    have : (d i : ℝ) / S ≤ 1 := (div_le_one hSpos).mpr (hdS i)
    linarith
  intro q
  induction q with
  | zero => intro s; simpa [expected] using hf s
  | succ q ih =>
    intro s
    rw [expected]
    split_ifs with h
    · subst h; simpa using hf ∅
    · have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr h
      have hDpos : 0 < ∑ j ∈ s, (d j : ℝ) :=
        Finset.sum_pos (fun i _ => by exact_mod_cast hd i) hne
      have hDS : ∑ j ∈ s, (d j : ℝ) ≤ S := by
        rw [← hS]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => by positivity)
      generalize hDdef : ∑ j ∈ s, (d j : ℝ) = D at hDpos hDS
      have hsum1 : ∑ i ∈ s, (d i : ℝ) / D = 1 := by
        rw [← Finset.sum_div, hDdef]; exact div_self hDpos.ne'
      have h1 : ∀ i ∈ s, (d i : ℝ) / D * expected d f q (s.erase i) ≤
          (d i : ℝ) / D * (C + ((∑ j ∈ s, g j * (1 - (d j : ℝ) / S) ^ q)
            - g i * (1 - (d i : ℝ) / S) ^ q)) := by
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := ih (s.erase i)
        rw [Finset.sum_erase_eq_sub hi] at this
        exact this
      have e1 : ∀ i, (d i : ℝ) / D * (C + ((∑ j ∈ s, g j * (1 - (d j : ℝ) / S) ^ q)
            - g i * (1 - (d i : ℝ) / S) ^ q)) =
          (d i : ℝ) / D * (C + (∑ j ∈ s, g j * (1 - (d j : ℝ) / S) ^ q))
            - (d i : ℝ) / D * (g i * (1 - (d i : ℝ) / S) ^ q) := by intro i; ring
      have e2 : ∀ i, g i * (1 - (d i : ℝ) / S) ^ q * (1 - (d i : ℝ) / D) =
          g i * (1 - (d i : ℝ) / S) ^ q - (d i : ℝ) / D * (g i * (1 - (d i : ℝ) / S) ^ q) := by
        intro i; ring
      calc ∑ i ∈ s, (d i : ℝ) / D * expected d f q (s.erase i)
          ≤ ∑ i ∈ s, (d i : ℝ) / D * (C + ((∑ j ∈ s, g j * (1 - (d j : ℝ) / S) ^ q)
            - g i * (1 - (d i : ℝ) / S) ^ q)) := Finset.sum_le_sum h1
        _ = C + ∑ i ∈ s, g i * (1 - (d i : ℝ) / S) ^ q * (1 - (d i : ℝ) / D) := by
          simp only [e1, e2, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1]; ring
        _ ≤ C + ∑ i ∈ s, g i * (1 - (d i : ℝ) / S) ^ (q + 1) := by
          apply add_le_add_right
          apply Finset.sum_le_sum
          intro i _
          rw [pow_succ, ← mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hg i) (pow_nonneg (hρ i) q))
          have : (d i : ℝ) / S ≤ (d i : ℝ) / D :=
            div_le_div_of_nonneg_left (by positivity) hDpos hDS
          linarith

open Finset OMA.S_mo_432968 in
lemma OMA.top432968 {n : ℕ} (d : Fin n → ℕ) (m : ℕ) (L : ℝ) (hL : 0 ≤ L) (s : Finset (Fin n)) :
    ((topDegrees d m s : ℕ) : ℝ) ≤ m * L + ∑ i ∈ s, (if L < (d i : ℝ) then (d i : ℝ) else 0) := by
  have hg : ∀ i : Fin n, 0 ≤ (if L < (d i : ℝ) then (d i : ℝ) else 0) := by
    intro i; split_ifs <;> positivity
  unfold topDegrees
  rcases (s.powersetCard m).eq_empty_or_nonempty with h | h
  · rw [h, Finset.sup_empty]
    have := Finset.sum_nonneg (s := s) (fun i _ => hg i)
    have : 0 ≤ (m : ℝ) * L := by positivity
    simp only [bot_eq_zero, Nat.cast_zero]
    linarith
  · obtain ⟨u, hu, hEq⟩ := Finset.exists_mem_eq_sup _ h (fun u => ∑ i ∈ u, d i)
    rw [hEq]
    rw [Finset.mem_powersetCard] at hu
    push_cast
    calc ∑ i ∈ u, (d i : ℝ) ≤ ∑ i ∈ u, (L + (if L < (d i : ℝ) then (d i : ℝ) else 0)) := by
          apply Finset.sum_le_sum
          intro i _
          split_ifs with hi
          · linarith
          · have hi2 := not_lt.mp hi; linarith
      _ = m * L + ∑ i ∈ u, (if L < (d i : ℝ) then (d i : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, hu.2, nsmul_eq_mul]
      _ ≤ m * L + ∑ i ∈ s, (if L < (d i : ℝ) then (d i : ℝ) else 0) := by
          apply add_le_add_right
          exact Finset.sum_le_sum_of_subset_of_nonneg hu.1 (fun i _ _ => hg i)

open Finset OMA.S_mo_432968 in
lemma OMA.core432968 {n : ℕ} (q m : ℕ) (d : Fin n → ℕ) (S : ℝ) (hSpos : 0 < S)
    (hd : ∀ i, 0 < d i) (hS : ∑ i, (d i : ℝ) = S) (L : ℝ) (hL : 0 ≤ L) :
    expected d (fun s => ((topDegrees d m s : ℕ) : ℝ)) q Finset.univ
      ≤ m * L + S * Real.exp (-(q : ℝ) * L / S) := by
  have hg : ∀ i : Fin n, 0 ≤ (if L < (d i : ℝ) then (d i : ℝ) else 0) := by
    intro i; split_ifs <;> positivity
  have hk := OMA.key432968 d (fun s => ((topDegrees d m s : ℕ) : ℝ)) (m * L) S
    (fun i => if L < (d i : ℝ) then (d i : ℝ) else 0) hg hd hSpos hS
    (fun s => OMA.top432968 d m L hL s) q Finset.univ
  refine hk.trans ?_
  apply add_le_add_right
  rw [← hS, Finset.sum_mul, hS]
  apply Finset.sum_le_sum
  intro i _
  have hdS : (d i : ℝ) ≤ S := by
    rw [← hS]
    exact Finset.single_le_sum (f := fun i => (d i : ℝ)) (fun j _ => by positivity) (Finset.mem_univ i)
  have hρ : 0 ≤ 1 - (d i : ℝ) / S := by
    have : (d i : ℝ) / S ≤ 1 := (div_le_one hSpos).mpr hdS
    linarith
  have hexp : (1 - (d i : ℝ) / S) ^ q ≤ Real.exp (-(q : ℝ) * (d i : ℝ) / S) := by
    have h1 : 1 - (d i : ℝ) / S ≤ Real.exp (-((d i : ℝ) / S)) := by
      have := Real.add_one_le_exp (-((d i : ℝ) / S)); linarith
    have h2 := pow_le_pow_left₀ hρ h1 q
    rw [← Real.exp_nat_mul] at h2
    have e : (q : ℝ) * (-((d i : ℝ) / S)) = -(q : ℝ) * (d i : ℝ) / S := by ring
    rw [e] at h2; exact h2
  show (if L < (d i : ℝ) then (d i : ℝ) else 0) * (1 - (d i : ℝ) / S) ^ q ≤ _
  split_ifs with hi
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine hexp.trans (Real.exp_le_exp.mpr ?_)
    apply div_le_div_of_nonneg_right _ hSpos.le
    have : (q : ℝ) * L ≤ q * d i := mul_le_mul_of_nonneg_left hi.le (by positivity)
    linarith
  · rw [zero_mul]; positivity

theorem OMA.solution : type_of% @OMA.S_mo_432968.main := by
  intro n q m d hn hm hqm hd hsum S E
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hSpos : 0 < S := by show (0 : ℝ) < 2 * ((n : ℝ) - 1); linarith
  have hS : ∑ i, (d i : ℝ) = S := by
    have := congrArg (Nat.cast : ℕ → ℝ) hsum
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at this
    exact this
  have hcore := OMA.core432968 q m d S hSpos hd hS
  refine ⟨hcore, ?_⟩
  intro hmq
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hqpos : (0 : ℝ) < q := by
    have : 0 < q := lt_of_lt_of_le hm hmq
    exact_mod_cast this
  have hmq' : (m : ℝ) ≤ q := by exact_mod_cast hmq
  have hlog : 0 ≤ Real.log ((q : ℝ) / m) := Real.log_nonneg ((one_le_div hmpos).mpr hmq')
  have h := hcore (S / q * Real.log ((q : ℝ) / m)) (by positivity)
  have e : -(q : ℝ) * (S / q * Real.log ((q : ℝ) / m)) / S = -Real.log ((q : ℝ) / m) := by
    field_simp
  rw [e, Real.exp_neg, Real.exp_log (by positivity)] at h
  refine h.trans (le_of_eq ?_)
  field_simp
  ring
