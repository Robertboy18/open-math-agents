import OMAStatements.S_mo_359679

open OMA.S_mo_359679

theorem OMA.solution : type_of% @OMA.S_mo_359679.main := by
  classical
  intro p hp hinj
  letI : Fact p.Prime := ⟨hp⟩
  have h1 : (1 : ℚ≥0) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℚ≥0) ≠ 0 := ne_of_gt (zero_lt_one.trans h1)
  have he : p • rootExponent p 1 = rootExponent p 0 := by
    apply Subtype.ext
    change p • (1 / (p : ℚ≥0) ^ 1) = 1 / (p : ℚ≥0) ^ 0
    simp [nsmul_eq_mul, hp0]
  have hm : rootMonomial p 1 ^ p = rootMonomial p 0 := by
    simp [rootMonomial, AddMonoidAlgebra.single_pow, he]
  let k := p - 1
  let x := rootMonomial p 1 ^ k
  have hxpow : x ^ p = rootMonomial p 0 ^ k := by
    calc
      x ^ p = rootMonomial p 1 ^ (k * p) := (pow_mul _ _ _).symm
      _ = (rootMonomial p 1 ^ p) ^ k := by rw [Nat.mul_comm k p, pow_mul]
      _ = _ := by rw [hm]
  let q := Ideal.Quotient.mk (quotientIdeal p)
  have hzero : q x ^ p = 0 := by
    rw [← map_pow, hxpow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hx : q x = 0 := by
    apply hinj
    change q x ^ p = 0 ^ p
    rw [zero_pow hp.ne_zero, hzero]
  have hmem : x ∈ Ideal.span {rootMonomial p 0 ^ k} :=
    Ideal.Quotient.eq_zero_iff_mem.mp hx
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
  let a := k • rootExponent p 1
  let b := k • rootExponent p 0
  have hk : 0 < k := Nat.sub_pos_of_lt hp.one_lt
  have hlt : (a : ℚ≥0) < (b : ℚ≥0) := by
    change k • (1 / (p : ℚ≥0) ^ 1) < k • (1 / (p : ℚ≥0) ^ 0)
    simp only [pow_one, pow_zero, div_one, nsmul_eq_mul, one_div]
    exact mul_lt_mul_of_pos_left (inv_lt_one_of_one_lt₀ h1) (by exact_mod_cast hk)
  have hn : ∀ d : exponents p, b + d ≠ a := by
    intro d hd
    have hab : (a : ℚ≥0) = (b : ℚ≥0) + (d : ℚ≥0) :=
      congrArg Subtype.val hd.symm
    exact (not_lt_of_ge (hab ▸ le_self_add)) hlt
  have hg' : AddMonoidAlgebra.single a (1 : ZMod p) =
      AddMonoidAlgebra.single b 1 * g := by
    simpa only [x, a, b, rootMonomial, AddMonoidAlgebra.single_pow, one_pow] using hg
  have hh := congrArg (fun f : RootPolynomialRing p => f.coeff a) hg'
  change (AddMonoidAlgebra.single a (1 : ZMod p)).coeff a =
    (AddMonoidAlgebra.single b 1 * g).coeff a at hh
  simp [AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne _ _ hn] at hh
