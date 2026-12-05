import OMAStatements.S_mo_234306

theorem mo234306_natDegree_le {R : Type*} [CommRing R] (c : R) :
    (((1 : Polynomial R) - Polynomial.C c * Polynomial.X)^2).natDegree ≤ 2 := by
  have h1 : ((1 : Polynomial R) - Polynomial.C c * Polynomial.X).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    rw [Polynomial.natDegree_one]
    exact max_le (Nat.zero_le _) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
  calc (((1 : Polynomial R) - Polynomial.C c * Polynomial.X)^2).natDegree
      ≤ 2 * ((1 : Polynomial R) - Polynomial.C c * Polynomial.X).natDegree :=
        Polynomial.natDegree_pow_le
    _ ≤ 2 := by omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234306.main) := by
  intro h
  have hinf := h 0 1 (by norm_num)
  apply hinf
  convert Set.finite_empty
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hp, hdeg⟩
  have := mo234306_natDegree_le (R := ZMod p)
    ((@OMA.S_mo_234306.trace 0 1 p ⟨hp.1.ne_zero⟩ : ℤ) : ZMod p)
  omega
