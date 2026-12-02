import OMAStatements.S_mo_242404

open OMA.S_mo_242404

lemma mo242_entries (a b s t : ℤ) (h : a*t - b*s ≠ 0) :
    ∃ x y v w : ℤ, x*w - y*v = 1 ∧
      |a*x + b*v| + |s*x + t*v| ≤ |a*t - b*s| ∧
      |a*y + b*w| + |s*y + t*w| ≤ |a*t - b*s| := by
  let g : ℤ := Int.gcd a b
  obtain ⟨p, hp⟩ : g ∣ a := Int.gcd_dvd_left a b
  obtain ⟨q, hq⟩ : g ∣ b := Int.gcd_dvd_right a b
  obtain ⟨x, y, hxy⟩ : ∃ x y : ℤ, g = a*x + b*y :=
    ⟨_, _, Int.gcd_eq_gcd_ab a b⟩
  have hg0 : g ≠ 0 := by
    intro hz
    apply h
    simp [hp, hq, hz]
  have hg : 1 ≤ g := by
    have : 0 ≤ g := Int.natCast_nonneg _
    omega
  have huv : p*x + q*y = 1 := by
    apply mul_left_cancel₀ hg0 (a := g)
    calc
      g * (p*x + q*y) = (g*p)*x + (g*q)*y := by ring
      _ = g * 1 := by rw [← hp, ← hq, ← hxy, mul_one]
  let c := s*(-q) + t*p
  let e := s*x + t*y
  have hd : a*t - b*s = g*c := by rw [hp, hq]; dsimp [c]; ring
  have hc : c ≠ 0 := by intro hz; exact h (by simp [hd, hz])
  have hc1 : 1 ≤ |c| := by have := abs_pos.mpr hc; omega
  let k := e / c
  have hm : e - c*k = e % c := by
    have ht := Int.emod_add_mul_ediv e c
    dsimp [k]
    linarith
  have hlt := Int.emod_lt_abs e hc
  have hn := Int.emod_nonneg e hc
  refine ⟨x+q*k, -q, y-p*k, p, ?_, ?_, ?_⟩
  · calc
      _ = p*x + q*y := by ring
      _ = 1 := huv
  · have htop : a*(x+q*k) + b*(y-p*k) = g := by
      calc
        _ = (g*p)*x + (g*q)*y := by rw [hp, hq]; ring
        _ = g := by rw [← hp, ← hq, ← hxy]
    have hbot : s*(x+q*k) + t*(y-p*k) = e - c*k := by dsimp [e,c]; ring
    rw [htop, hbot, hm, hd, abs_mul, abs_of_nonneg (by omega : 0 ≤ g),
      abs_of_nonneg hn]
    nlinarith [mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr hc1)]
  · have htop : a*(-q) + b*p = 0 := by rw [hp,hq]; ring
    change |a*(-q) + b*p| + |c| ≤ _
    rw [htop, abs_zero, zero_add, hd, abs_mul, abs_of_nonneg (by omega : 0 ≤ g)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hg) (abs_nonneg c)]

lemma mo242_cols (M : Mat) (h : M.det ≠ 0) :
    ∃ U : Unimod, ∀ j, |(M * (U : Mat)) 0 j| + |(M * (U : Mat)) 1 j| ≤ |M.det| := by
  rw [Matrix.det_fin_two] at h
  obtain ⟨x,y,v,w,hd,h0,h1⟩ := mo242_entries _ _ _ _ h
  let V : Mat := !![x,y;v,w]
  have hv : V.det = 1 := by simpa only [V, Matrix.det_fin_two_of] using hd
  obtain ⟨u, hu⟩ : IsUnit V := V.isUnit_iff_isUnit_det.mpr (hv ▸ isUnit_one)
  refine ⟨u, fun j => ?_⟩
  rw [hu, Matrix.det_fin_two]
  fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> first | exact h0 | exact h1

lemma mo242_norm (A H : Mat) (z : ℂ) (D : ℤ) (j : Fin 2)
    (hh : |H 0 j| + |H 1 j| ≤ D) :
    ‖((A*H) 0 j : ℂ) - z * ((A*H) 1 j : ℂ)‖ ≤
    (D : ℝ) * max ‖(A 0 0 : ℂ) - z*(A 1 0 : ℂ)‖ ‖(A 0 1 : ℂ) - z*(A 1 1 : ℂ)‖ := by
  let X := (A 0 0 : ℂ) - z*(A 1 0 : ℂ)
  let Y := (A 0 1 : ℂ) - z*(A 1 1 : ℂ)
  let m := max ‖X‖ ‖Y‖
  have hm : 0 ≤ m := (norm_nonneg X).trans (le_max_left _ _)
  have he : ((A*H) 0 j : ℂ) - z * ((A*H) 1 j : ℂ) =
      (H 0 j : ℂ)*X + (H 1 j : ℂ)*Y := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, X, Y]
    ring
  have hh' : |(H 0 j : ℝ)| + |(H 1 j : ℝ)| ≤ (D : ℝ) := by exact_mod_cast hh
  rw [he]
  calc
    _ ≤ _ := norm_add_le _ _
    _ = |(H 0 j : ℝ)| * ‖X‖ + |(H 1 j : ℝ)| * ‖Y‖ := by simp only [norm_mul, Complex.norm_intCast]
    _ ≤ |(H 0 j : ℝ)| * m + |(H 1 j : ℝ)| * m :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
    _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hh' hm

lemma mo242_measure {d : ℕ} (a : ℂ) (z : Fin d → ℂ) (A H : Mat) (D : ℤ)
    (hh : ∀ j, |H 0 j| + |H 1 j| ≤ D) :
    measure a z (A*H) ≤ (D : ℝ)^d * measure a z A := by
  let f (P : Mat) (i : Fin d) :=
    max ‖(P 0 0 : ℂ) - z i*(P 1 0 : ℂ)‖ ‖(P 0 1 : ℂ) - z i*(P 1 1 : ℂ)‖
  have hf (i) : f (A*H) i ≤ (D : ℝ) * f A i :=
    max_le (mo242_norm A H (z i) D 0 (hh 0)) (mo242_norm A H (z i) D 1 (hh 1))
  change ‖a‖ * (∏ i, f (A*H) i) ≤ (D : ℝ)^d * (‖a‖ * ∏ i, f A i)
  calc
    _ ≤ ‖a‖ * (∏ i, ((D : ℝ) * f A i)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg a)
      exact Finset.prod_le_prod (fun i _ => (norm_nonneg _).trans (le_max_left _ _)) (fun i _ => hf i)
    _ = _ := by simp [Finset.prod_mul_distrib]; ring

theorem OMA.solution : type_of% @OMA.S_mo_242404.main := by
  intro d _ a _ z _ B hB
  unfold reduced
  rw [Real.mul_iInf_of_nonneg (by positivity)]
  apply le_ciInf
  intro T
  let M := ((↑T⁻¹ : Mat) * B)
  have hu : |(↑T⁻¹ : Mat).det| = 1 :=
    Int.isUnit_iff_abs_eq.mp ((↑T⁻¹ : Mat).isUnit_iff_isUnit_det.mp (T⁻¹).isUnit)
  have hM : |M.det| = |B.det| := by simp only [M, Matrix.det_mul, abs_mul, hu, one_mul]
  have hn : M.det ≠ 0 := by intro h; rw [h, abs_zero] at hM; omega
  obtain ⟨U,hU⟩ := mo242_cols M hn
  have hprod : (T : Mat) * (M * (U : Mat)) = B * (U : Mat) := by simp [M, ← mul_assoc]
  calc
    _ ≤ OMA.S_mo_242404.measure a z (B * (U : Mat)) := by
      apply ciInf_le
      refine ⟨0, ?_⟩
      rintro _ ⟨u,rfl⟩
      unfold OMA.S_mo_242404.measure
      positivity
    _ ≤ _ := by
      rw [← hprod, one_mul]
      exact mo242_measure a z _ _ _ (fun j => (hU j).trans_eq hM)
