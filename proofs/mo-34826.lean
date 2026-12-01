import OMAStatements.S_mo_34826

open OMA.S_mo_34826

variable {R : Type*} [CommRing R]

lemma mo34826_bounds {n d : ℕ} (hn : 0 < n) (hd : d ∈ n.divisors.erase 1) :
    0 < n / d ∧ n / d < n := by
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hd
  have hp := Nat.pos_of_mem_divisors hmem
  have hdvd := (Nat.mem_divisors.mp hmem).1
  exact ⟨Nat.div_pos (Nat.le_of_dvd hn hdvd) hp, Nat.div_lt_self hn (by omega)⟩

lemma mo34826_rel (P Q U : ℕ → LaurentPolynomial R)
    (h : ∀ n, 0 < n → P n + Q n = U n) (k : ℕ) :
    ∀ n, 0 < n → (step^[k] P) n + (step^[k] Q) n = (step^[k] U) n := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro n hn
    simp only [Function.iterate_succ_apply', step, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [← mul_add, ← map_add, ih _ (mo34826_bounds hn hd).1]

lemma mo34826_vanish (P : ℕ → LaurentPolynomial R) (k : ℕ) :
    ∀ n, 0 < n → n ≤ k → (step^[k] P) n = 0 := by
  induction k with
  | zero => intro n hn hnk; omega
  | succ k ih =>
    intro n hn hnk
    rw [Function.iterate_succ_apply']
    change (∑ d ∈ n.divisors.erase 1, weight d * dilate d ((step^[k] P) (n / d))) = 0
    apply Finset.sum_eq_zero
    intro d hd
    obtain ⟨hp, hlt⟩ := mo34826_bounds hn hd
    rw [ih _ hp (by omega), map_zero, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_34826.main := by
  intro R _ F L h n hn
  let G := fun j => Polynomial.toLaurent (F j)
  let H := fun j => Polynomial.toLaurent (L j)
  have hr : ∀ j, 0 < j → G j + step G j = H j := by
    intro j hj
    have he := h j hj
    change (∑ d ∈ j.divisors, weight d * dilate d (G (j / d))) = H j at he
    rw [← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.2 hj.ne')] at he
    have h1 : dilate 1 = RingHom.id (LaurentPolynomial R) := by
      unfold dilate
      rw [one_smul, AddMonoidAlgebra.mapDomainRingHom_id]
    simpa only [Nat.div_one, weight, Nat.sub_self, pow_zero, h1, RingHom.id_apply,
      one_mul, step] using he
  have ht (k : ℕ) : (step^[k] G) n + (step^[k+1] G) n = (step^[k] H) n :=
    mo34826_rel G (step G) H hr k n hn
  have hs (m : ℕ) : G n =
      (∑ k ∈ Finset.range m, (-1 : LaurentPolynomial R)^k * (step^[k] H) n) +
        (-1 : LaurentPolynomial R)^m * (step^[m] G) n := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ, ← ht m]
      linear_combination ih
  simpa only [mo34826_vanish G n n hn (le_refl n), mul_zero, add_zero] using hs n
