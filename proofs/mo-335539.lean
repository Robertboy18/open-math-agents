import OMAStatements.S_mo_335539

open Polynomial
open OMA.S_mo_335539

def applyFactors (i : ℕ) (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, k => f k
  | m + 1, k => applyFactors i f m k -
      (if i ≤ k then applyFactors i f m (k - i) else 0)

lemma applyFactors_correct (p : ℤ[X]) (i m k : ℕ) :
    (p * (1 - X ^ i) ^ m).coeff k = applyFactors i p.coeff m k := by
  induction m generalizing k with
  | zero => simp [applyFactors]
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, mul_sub, mul_one, coeff_sub, coeff_mul_X_pow']
    simp only [ih, applyFactors]

lemma applyFactors_stable (i : ℕ) (f : ℕ → ℤ) (m k : ℕ) (hk : k < i) :
    applyFactors i f m k = f k := by
  induction m with
  | zero => rfl
  | succ m ih => simp [applyFactors, not_le.mpr hk, ih]

def prodCoefficients : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => applyFactors (n+1) (prodCoefficients n) (n+1) k

lemma prodCoefficients_correct (n : ℕ) :
    (∏ i ∈ Finset.Icc 1 n, (1 - X ^ i) ^ i : ℤ[X]).coeff = prodCoefficients n := by
  induction n with
  | zero =>
    funext k
    simp [prodCoefficients, coeff_one]
  | succ n ih =>
    funext k
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (a := 1) (b := n) (by omega),
      Finset.prod_insert (by simp)]
    rw [mul_comm, applyFactors_correct, ih]
    rfl

lemma prodCoefficients_nine (k : ℕ) (hk : k ≤ 9) :
    prodCoefficients 9 k = claimed k := by
  interval_cases k <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_335539.main := by
  intro N hN k hk
  rw [prodCoefficients_correct]
  induction N, hN using Nat.le_induction with
  | base => exact prodCoefficients_nine k hk
  | succ n hn ih =>
    exact (applyFactors_stable (n+1) (prodCoefficients n) (n+1) k (by omega)).trans ih
