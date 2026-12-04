import OMAStatements.S_mo_394858

namespace OMA.MO394858

lemma linIndep_one_sqrt_two : LinearIndependent ℚ ![(1 : ℝ), Real.sqrt 2] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases ht : t = 0
  · subst ht
    simp only [zero_smul, add_zero, Rat.smul_def, mul_one, Rat.cast_eq_zero] at hst
    exact ⟨hst, rfl⟩
  · exfalso
    have h2 : Real.sqrt 2 = ((-s / t : ℚ) : ℝ) := by
      rw [Rat.smul_def, Rat.smul_def, mul_one] at hst
      have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht
      push_cast
      field_simp
      linarith
    exact irrational_sqrt_two ⟨-s / t, h2.symm⟩

lemma isAlg_sqrt_two : IsAlgebraic ℚ (Real.sqrt 2) := by
  apply IsAlgebraic.of_pow (n := 2) (by norm_num)
  rw [Real.sq_sqrt (by norm_num)]
  exact_mod_cast isAlgebraic_natCast (R := ℚ) (A := ℝ) 2

lemma key (x : ℚ) (hx : |Real.sqrt 2 - x| < 1 / (x.den : ℝ) ^ 2) :
    ∃ (q : ℕ) (z : Fin 2 → ℤ), 0 < q ∧
      ∀ i, ((![(1 : ℚ), x] : Fin 2 → ℚ) i : ℝ) = (z i : ℝ) / (q : ℝ) ∧
        |(![(1 : ℝ), Real.sqrt 2] : Fin 2 → ℝ) i - ((![(1 : ℚ), x] : Fin 2 → ℚ) i : ℝ)|
          ≤ 1 / (q : ℝ) ^ (1 + 1 / ((2 : ℕ) : ℝ) + 1 / 4) := by
  have hd : (1 : ℝ) ≤ (x.den : ℝ) := by exact_mod_cast x.pos
  have hd0 : (0 : ℝ) < (x.den : ℝ) := by linarith
  have hexp : (1 + 1 / ((2 : ℕ) : ℝ) + 1 / 4 : ℝ) = 7 / 4 := by norm_num
  have hpow : (x.den : ℝ) ^ ((7 : ℝ) / 4) ≤ (x.den : ℝ) ^ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le hd (show (7 : ℝ) / 4 ≤ 2 by norm_num)
    rwa [Real.rpow_two] at this
  have hpos : (0 : ℝ) < (x.den : ℝ) ^ ((7 : ℝ) / 4) := Real.rpow_pos_of_pos hd0 _
  refine ⟨x.den, ![(x.den : ℤ), x.num], x.pos, ?_⟩
  intro i
  rw [hexp]
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, Rat.cast_one, Int.cast_natCast, sub_self,
      abs_zero]
    refine ⟨(div_self hd0.ne').symm, ?_⟩
    positivity
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    refine ⟨Rat.cast_def x, ?_⟩
    refine hx.le.trans ?_
    exact one_div_le_one_div_of_le hpos hpow

end OMA.MO394858

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394858.main) := by
  intro h
  have hfin := h 2 (by norm_num) ![(1 : ℝ), Real.sqrt 2] (1 / 4)
    OMA.MO394858.linIndep_one_sqrt_two
    (by
      intro i
      fin_cases i
      · exact isAlgebraic_one
      · exact OMA.MO394858.isAlg_sqrt_two)
    (by norm_num)
  have hinf := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational irrational_sqrt_two
  have himg : ((fun x : ℚ => (![(1 : ℚ), x] : Fin 2 → ℚ)) ''
      {q : ℚ | |Real.sqrt 2 - q| < 1 / (q.den : ℝ) ^ 2}).Infinite := by
    refine hinf.image ?_
    intro x _ y _ hxy
    have := congrFun hxy 1
    simpa using this
  apply himg
  refine hfin.subset ?_
  rintro r ⟨x, hx, rfl⟩
  exact OMA.MO394858.key x hx
