import OMAStatements.S_mo_72924

open Polynomial OMA.S_mo_72924

variable {K : Type} [Field K]

lemma mo72924_nat (p : K[X]) (n : ℕ) :
    p.toLaurent.coeff (n : ℤ) = p.coeff n := by
  let f := (Nat.castEmbedding : ℕ ↪ ℤ)
  change p.toFinsupp.coeff.mapDomain f (f n) = p.coeff n
  rw [Finsupp.mapDomain_apply f.injective, Polynomial.toFinsupp_apply]

lemma mo72924_neg (p : K[X]) (i : ℤ) (hi : i < 0) :
    p.toLaurent.coeff i = 0 := by
  change p.toFinsupp.coeff.mapDomain (Nat.castEmbedding : ℕ ↪ ℤ) i = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨n, hn⟩
  change (n : ℤ) = i at hn
  omega

lemma mo72924_const_mem (a : K) :
    (C a, C a) ∈ endRing K := by
  change toLaurent (C a) = LaurentPolynomial.invert (toLaurent (C a))
  rw [Polynomial.toLaurent_C, LaurentPolynomial.invert_C]

lemma mo72924_constant (p q : K[X]) (h : (p, q) ∈ endRing K) :
    ∃ a : K, p = C a ∧ q = C a := by
  change p.toLaurent = LaurentPolynomial.invert q.toLaurent at h
  let a := p.coeff 0
  have hp : p = C a := by
    ext n
    cases n with
    | zero => simp [a]
    | succ m =>
      have hn := congrArg (fun t : LaurentPolynomial K => t.coeff ((m+1 : ℕ) : ℤ)) h
      change p.toLaurent.coeff ((m+1 : ℕ) : ℤ) =
        (LaurentPolynomial.invert q.toLaurent).coeff ((m+1 : ℕ) : ℤ) at hn
      rw [mo72924_nat, LaurentPolynomial.invert_apply,
        mo72924_neg q _ (by omega)] at hn
      simpa [Polynomial.coeff_C] using hn
  refine ⟨a, hp, ?_⟩
  apply Polynomial.toLaurent_injective
  apply LaurentPolynomial.invert.injective
  rw [← h, hp, Polynomial.toLaurent_C, LaurentPolynomial.invert_C]

theorem OMA.solution : type_of% @OMA.S_mo_72924.main := by
  intro K inst
  constructor
  · rintro ⟨⟨p, q⟩, h⟩ he
    obtain ⟨a, rfl, rfl⟩ := mo72924_constant p q h
    have ha : a ≠ 0 := by
      rintro rfl
      apply he
      apply Subtype.ext
      change (C (0 : K), C (0 : K)) = (0, 0)
      simp
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨(C a⁻¹, C a⁻¹), mo72924_const_mem _⟩, ?_⟩
    apply Subtype.ext
    change (C a * C a⁻¹, C a * C a⁻¹) = (1, 1)
    simp [← map_mul, ha]
  · refine ⟨⊤, Ideal.span ({X} : Set K[X]), IsNoetherian.noetherian _,
      IsNoetherian.noetherian _, ?_, Or.inl top_ne_bot, Or.inr ?_⟩
    · rw [Ideal.map_top, Ideal.map_span, Set.image_singleton]
      symm
      apply Ideal.span_singleton_eq_top.mpr
      change IsUnit (LaurentPolynomial.invert (toLaurent (X : K[X])))
      rw [Polynomial.toLaurent_X, LaurentPolynomial.invert_T]
      exact LaurentPolynomial.isUnit_T _
    · exact fun h => Polynomial.not_isUnit_X (Ideal.span_singleton_eq_top.mp h)
