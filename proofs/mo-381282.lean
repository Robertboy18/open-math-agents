import OMAStatements.S_mo_381282

open Real

theorem mo381282_alg {p S C G1 G2 D1 D2 : ℂ} (hp : p ≠ 0) (hS : S ≠ 0) (hg1 : G1 ≠ 0) (hg2 : G2 ≠ 0)
    (E1 : D1 * G2 + G1 * (D2 * -1) = (0 * S - p * (C * (p * 1))) / S ^ 2)
    (E2 : G1 * G2 = p / S) :
    1 / p * (D2 / G2) - 1 / p * (D1 / G1) = C / S := by
  have k1 : G1 * D2 - D1 * G2 = p ^ 2 * C / S ^ 2 := by
    rw [show G1 * D2 - D1 * G2 = -(D1 * G2 + G1 * (D2 * -1)) by ring, E1]; ring
  have k2 : 1 / p * (D2 / G2) - 1 / p * (D1 / G1) = 1 / p * ((G1 * D2 - D1 * G2) / (G1 * G2)) := by
    field_simp
  rw [k2, k1, E2]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_381282.main := by
  intro x hx
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set s : ℂ := x / π with hs
  have hps : (π : ℂ) * s = x := by rw [hs]; field_simp
  have h1 : ∀ m : ℕ, s ≠ -m := by
    intro m hm
    apply hx
    rw [Complex.sin_eq_zero_iff]
    refine ⟨-(m : ℤ), ?_⟩
    rw [← hps, hm]; push_cast; ring
  have h2 : ∀ m : ℕ, 1 - s ≠ -m := by
    intro m hm
    apply hx
    rw [Complex.sin_eq_zero_iff]
    refine ⟨(m : ℤ) + 1, ?_⟩
    have : s = 1 + m := by linear_combination -hm
    rw [← hps, this]; push_cast; ring
  have hG1 := (Complex.differentiableAt_Gamma s h1).hasDerivAt
  have hG2 := (Complex.differentiableAt_Gamma (1 - s) h2).hasDerivAt
  have hcomp : HasDerivAt (fun z => Complex.Gamma (1 - z))
      (deriv Complex.Gamma (1 - s) * (-1)) s := by
    have := (hasDerivAt_id s).const_sub (1 : ℂ)
    exact hG2.comp s (by simpa using this)
  have hprod := hG1.fun_mul hcomp
  have hsin : HasDerivAt (fun z => Complex.sin ((π : ℂ) * z))
      (Complex.cos ((π : ℂ) * s) * ((π : ℂ) * 1)) s :=
    ((hasDerivAt_id s).const_mul (π : ℂ)).csin
  have hS : Complex.sin ((π : ℂ) * s) ≠ 0 := by rwa [hps]
  have hquot := (hasDerivAt_const s (π : ℂ)).fun_div hsin hS
  have hfun : (fun z => Complex.Gamma z * Complex.Gamma (1 - z)) =
      fun z => (π : ℂ) / Complex.sin ((π : ℂ) * z) := by
    funext z; exact Complex.Gamma_mul_Gamma_one_sub z
  rw [hfun] at hprod
  have E1 := hprod.unique hquot
  have E2 := Complex.Gamma_mul_Gamma_one_sub s
  rw [hps] at E1 E2
  have hg1 := Complex.Gamma_ne_zero h1
  have hg2 := Complex.Gamma_ne_zero h2
  simp only [Complex.digamma_def, logDeriv_apply, Complex.cot_eq_cos_div_sin]
  exact mo381282_alg hpi hx hg1 hg2 E1 E2
