import OMAStatements.S_arxiv_2005_03128

open Polynomial OMA.S_arxiv_2005_03128

lemma oma_monomial_step (a c : ℤ) (n : ℕ) :
    dM a (C c * X ^ n) = C (c * ((n : ℤ) + a)) * X ^ (n + 1) := by
  unfold dM d
  rw [derivative_C_mul_X_pow]
  cases n with
  | zero => simp [map_mul, mul_assoc]
  | succ n =>
    simp only [Nat.succ_sub_one, map_mul, map_add, pow_succ]
    ring

lemma oma_factorial_choose (a : ℤ) (l k : ℕ) :
    (k.factorial : ℤ) * Ring.choose ((l : ℤ) + k + a - 1) k =
      (ascPochhammer ℤ k).eval ((l : ℤ) + a) := by
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    Polynomial.descPochhammer_smeval_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval]
  congr 1 <;> ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_03128.main := by
  intro a l k
  rw [oma_factorial_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, oma_monomial_step, ascPochhammer_succ_eval]
    simp only [Nat.cast_add, Nat.add_succ]
    rw [show (l : ℤ) + k + a = l + a + k by ring]
