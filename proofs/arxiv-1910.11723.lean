import OMAStatements.S_arxiv_1910_11723

open MvPolynomial
open OMA.S_arxiv_1910_11723

lemma pdTwiceX {m : ℕ} (a b i : Fin m) :
    pderiv a (pderiv b (X i : MvPolynomial (Fin m) ℝ)) = 0 := by
  by_cases h : i = b
  · subst i
    simp [pderiv_X_self, pderiv_one]
  · simp [pderiv_X_of_ne h]

lemma pdSwap {m : ℕ} (a b : Fin m) (f : MvPolynomial (Fin m) ℝ) :
    pderiv a (pderiv b f) = pderiv b (pderiv a f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [pderiv_mul, map_add, pdTwiceX, hp]
    ring

lemma pdUSum {m : ℕ} (a : Fin m) (S : Finset (Fin m)) :
    pderiv a (uSum S) = C (delta a S) := by
  classical
  by_cases h : a ∈ S <;>
    simp [uSum, delta, map_sum, pderiv_X, Pi.single_apply, Finset.sum_ite_eq,
      Finset.sum_ite_eq', h]

lemma pdEuler {m : ℕ} (k : ℝ) (a : Fin m) (f : MvPolynomial (Fin m) ℝ) :
    pderiv a (Eop k f) = pderiv a f + Eop k (pderiv a f) := by
  classical
  have h (i : Fin m) :
      pderiv a (X i * pderiv i f) =
        (if i = a then pderiv a f else 0) + X i * pderiv i (pderiv a f) := by
    rw [pderiv_mul, pdSwap a i f]
    by_cases hi : i = a
    · subst i
      simp [pderiv_X_self]
    · simp [hi, pderiv_X_of_ne hi]
  simp only [Eop, map_sub, map_sum, h, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq', pderiv_mul, pderiv_C] <;> ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11723.main := by
  intro n k A B a f
  constructor
  · rw [pderiv_mul, pdUSum, pdEuler]
    ring
  · rw [pderiv_mul, pdUSum]
    ring
