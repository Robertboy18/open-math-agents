import OMAStatements.S_mo_251068

open scoped BigOperators
open OMA.S_mo_251068

lemma registry_prod_monomials {ι : Type*} (s : Finset ι) (e : ι → Fin 2 →₀ ℕ)
    (w : ι → Polynomial ℚ) :
    (∏ j ∈ s, MvPolynomial.monomial (e j) (w j)) =
      MvPolynomial.monomial (∑ j ∈ s, e j) (∏ j ∈ s, w j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; rfl
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj, Finset.sum_insert hj, ih, MvPolynomial.monomial_mul]

lemma registry_deg_zero (a b : ℕ) : degree a b 0 = a := rfl

lemma registry_deg_one (a b : ℕ) : degree a b 1 = b := rfl

lemma registry_sum_degree {ι : Type*} [Fintype ι] (a b : ι → ℕ) (n d : ℕ) :
    (∑ i, degree (a i) (b i)) = degree n d ↔
      (∑ i, a i) = n ∧ (∑ i, b i) = d := by
  constructor
  · intro h
    constructor
    · simpa only [Finsupp.finsetSum_apply, registry_deg_zero] using
        congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
    · simpa only [Finsupp.finsetSum_apply, registry_deg_one] using
        congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
  · rintro ⟨ha, hb⟩
    ext i
    fin_cases i
    · rw [Finsupp.finsetSum_apply]
      exact ha
    · rw [Finsupp.finsetSum_apply]
      exact hb

theorem OMA.solution : type_of% @OMA.S_mo_251068.main := by
  classical
  intro n d
  unfold factor
  rw [Fintype.prod_sum, MvPolynomial.coeff_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  rw [registry_prod_monomials, MvPolynomial.coeff_monomial]
  simp only [registry_sum_degree]
