import OMAStatements.S_mo_489476
import Mathlib

open Polynomial

lemma shifted_add (p q : ℝ[X]) (j : ℕ) :
    (p + q).coeff j = p.coeff j + q.coeff j := by
  first
  | rfl
  | simp [Polynomial.coeff, Polynomial.toFinsupp_add]
  | simp [Polynomial.coeff, Polynomial.add_def]

lemma shifted_high (P : ℝ[X]) {i : ℕ} (h : P.natDegree < i) : P.coeff i = 0 := by
  by_contra hn
  exact h.not_ge (WithBot.coe_le_coe.mp ((le_degree_of_ne_zero hn).trans degree_le_natDegree))

lemma shifted_cmul (x : ℝ) (p : ℝ[X]) (j : ℕ) : (C x * p).coeff j = x * p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [mul_add, shifted_add, hp, hq]
  | monomial n r =>
    rw [C_mul_monomial, coeff_monomial, coeff_monomial]
    split <;> simp

lemma shifted_xmul (p : ℝ[X]) (j : ℕ) : (p * X).coeff (j+1) = p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_mul, shifted_add, hp, hq]
  | monomial n r => simp [monomial_mul_X, coeff_monomial]

lemma shifted_rec (a : ℝ) (n j : ℕ) :
    ((X + C a)^(n+1)).coeff (j+1) =
      ((X + C a)^n).coeff j + a * ((X + C a)^n).coeff (j+1) := by
  rw [pow_succ, mul_add, shifted_add, shifted_xmul, mul_comm _ (C a), shifted_cmul]

lemma shifted_top (a : ℝ) (n j : ℕ) (h : n ≤ j) :
    ((X + C a)^n).coeff j = if n = j then 1 else 0 := by
  induction n generalizing j with
  | zero => simp [coeff_one, eq_comm]
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [shifted_rec, ih j (by omega), ih (j+1) (by omega), if_neg (by omega : n ≠ j+1)]
      simp

lemma shifted_next (a : ℝ) (m : ℕ) :
    ((X + C a)^(m+1)).coeff m = a * ((m : ℝ) + 1) := by
  induction m with
  | zero => simp [shifted_add]
  | succ m ih =>
    rw [shifted_rec, ih, shifted_top a (m+1) (m+1) le_rfl, if_pos rfl, Nat.cast_succ]
    ring

lemma shifted_rep_bound (n : ℕ) (P : ℝ[X]) (hn : P.natDegree = n) :
    ∃ L : List (ℝ × ℝ × ℕ), L.length ≤ (n + 2) / 2 ∧
      P = (L.map (fun t => C t.1 * (X - C t.2.1) ^ t.2.2)).sum := by
  induction n using Nat.strong_induction_on generalizing P with
  | h n ih =>
    cases n with
    | zero =>
      refine ⟨[(P.coeff 0, 0, 0)], by change 1 ≤ (0 + 2) / 2; decide, ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, mul_one, add_zero]
      apply Polynomial.ext
      intro i
      cases i with
      | zero => simp
      | succ i => simp [shifted_high P (show P.natDegree < i+1 by omega)]
    | succ m =>
      let c := P.coeff (m + 1)
      let a := P.coeff m / (c * ((m : ℝ) + 1))
      let T : ℝ[X] := C c * (X + C a) ^ (m + 1)
      let Q := P - T
      have hc : c ≠ 0 := by
        change P.coeff (m + 1) ≠ 0
        rw [← hn, coeff_natDegree, leadingCoeff_ne_zero]
        intro hp
        simp [hp] at hn
      have hm : (m : ℝ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hvan : ∀ i, m ≤ i → Q.coeff i = 0 := by
        intro i hi
        change (P - C c * (X + C a) ^ (m + 1)).coeff i = 0
        rw [coeff_sub, shifted_cmul]
        rcases eq_or_lt_of_le hi with he | hlt
        · subst i
          rw [shifted_next]
          apply sub_eq_zero.mpr
          calc
            P.coeff m = a * (c * ((m : ℝ) + 1)) :=
              (div_eq_iff (mul_ne_zero hc hm)).mp rfl
            _ = c * (a * ((m : ℝ) + 1)) := by ring
        · rw [shifted_top a (m+1) i (by omega)]
          by_cases he : m + 1 = i
          · subst i
            simp [c]
          · rw [if_neg he, shifted_high P (by omega)]
            simp
      obtain ⟨L, hlen, hsum⟩ : ∃ L : List (ℝ × ℝ × ℕ),
          L.length ≤ (m + 1) / 2 ∧
          Q = (L.map (fun t => C t.1 * (X - C t.2.1) ^ t.2.2)).sum := by
        by_cases hQ : Q = 0
        · exact ⟨[], by simp, by simp [hQ]⟩
        · have hd : Q.natDegree < m := by
            by_contra! hle
            exact (leadingCoeff_ne_zero.mpr hQ) (hvan _ hle)
          obtain ⟨L, hl, hs⟩ := ih Q.natDegree (by omega) Q rfl
          exact ⟨L, by omega, hs⟩
      refine ⟨(c, -a, m + 1) :: L, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · simp only [List.map_cons, List.sum_cons, map_neg, sub_neg_eq_add]
        rw [← hsum]
        change P = T + (P - T)
        ring

theorem OMA.solution : type_of% @OMA.S_mo_489476.main := by
  constructor
  · ring
  · intro P
    exact shifted_rep_bound P.natDegree P rfl
