import OMAStatements.S_mo_315732
open OMA.S_mo_315732
open MeasureTheory Filter

lemma erf_lower_aux (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (2 / Real.sqrt Real.pi * Real.exp (-1)) * x ≤ erf x := by
  have hcont : Continuous (fun u : ℝ => Real.exp (-(u^2))) := by fun_prop
  have hint : (∫ _ in (0 : ℝ)..x, Real.exp (-1)) ≤
      ∫ u in (0 : ℝ)..x, Real.exp (-(u^2)) := by
    apply intervalIntegral.integral_mono_on hx intervalIntegrable_const
      (hcont.intervalIntegrable _ _)
    intro u hu
    apply Real.exp_le_exp.mpr
    have hu0 := hu.1
    have hu1 := hu.2.trans hx'
    nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu1)]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  unfold erf
  calc
    _ = (2 / Real.sqrt Real.pi) * (x * Real.exp (-1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hint (by positivity)

lemma dev_lower_aux (d : ℕ) (hd : 1 ≤ d) :
    (2 / Real.sqrt Real.pi * Real.exp (-1)) * Real.sqrt (d : ℝ) ≤
      deviation d 1 (fun _ : Fin d => true) := by
  let c := 2 / Real.sqrt Real.pi * Real.exp (-1)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 1 ≤ Real.sqrt (d : ℝ) := by
    simpa using Real.sqrt_le_sqrt hd'
  have hx : 1 / Real.sqrt (d : ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by linarith : 0 < Real.sqrt (d : ℝ))).mpr
    simpa using hs
  have hbound := erf_lower_aux (1 / Real.sqrt (d : ℝ)) (by positivity) hx
  have h : c * Real.sqrt (d : ℝ) ≤ (d : ℝ) * erf (1 / Real.sqrt (d : ℝ)) := by
    calc
      _ = c * ((d : ℝ) / Real.sqrt (d : ℝ)) := by rw [Real.div_sqrt]
      _ = (d : ℝ) * (c * (1 / Real.sqrt (d : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by positivity)
  have h' := Real.add_one_le_exp ((d : ℝ) * erf (1 / Real.sqrt (d : ℝ)))
  simpa [deviation, nsmul_eq_mul, c] using
    (show c * Real.sqrt (d : ℝ) ≤ Real.exp ((d : ℝ) * erf (1 / Real.sqrt (d : ℝ))) - 1 by
      linarith)

lemma term_lower_aux (d k : ℕ) (z : Fin d → Bool) :
    Real.exp ((k : ℝ) * deviation d 1 z * deviation d 1 z) / (4 : ℝ)^d ≤
      moment d d k 1 := by
  unfold moment
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ w : Fin d → Bool, Real.exp ((k : ℝ) * deviation d 1 z * deviation d 1 w) :=
      Finset.single_le_sum (fun w _ => Real.exp_nonneg _) (Finset.mem_univ z)
    _ ≤ _ := Finset.single_le_sum
      (f := fun v : Fin d → Bool => ∑ w : Fin d → Bool,
        Real.exp ((k : ℝ) * deviation d 1 v * deviation d 1 w))
      (fun v _ => Finset.sum_nonneg (fun w _ => Real.exp_nonneg _)) (Finset.mem_univ z)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315732.main) := by
  rintro ⟨C, hC, hb⟩
  let c := 2 / Real.sqrt Real.pi * Real.exp (-1)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt ((Real.log 4 + 1) / c^2)
  let k := m + 1
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hcoef : Real.log 4 + 1 < (k : ℝ) * c^2 := by
    apply ((div_lt_iff₀ (sq_pos_of_pos hc))).mp
    exact hm.trans_le (by exact_mod_cast (show m ≤ k by dsimp [k]; omega))
  have ht : Tendsto (fun d : ℕ => (d : ℝ) / Real.sqrt (d : ℝ)) atTop atTop := by
    simp only [Real.div_sqrt]
    exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hev := hb 1 k (by norm_num) (by norm_num) hk (fun d => d)
    (fun d hd => ⟨hd, le_rfl⟩) ht
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (C * (k : ℝ)^2)
  obtain ⟨d, hdB, hdL, hd⟩ := (hev.and (hlarge.and (eventually_ge_atTop (1 : ℕ)))).exists
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdL' : C * (k : ℝ)^2 < d := hdL
  have hB : moment d d k 1 ≤ Real.exp (C * (k : ℝ)^2) := by
    change moment d d k 1 ≤ Real.exp (C * 1^4 * (k : ℝ)^2 / (d : ℝ)^2 * (d : ℝ)^2) at hdB
    simpa [ne_of_gt hd'] using hdB
  let z : Fin d → Bool := fun _ => true
  let D := deviation d 1 z
  have hD : c * Real.sqrt (d : ℝ) ≤ D := dev_lower_aux d hd
  have hsq : c^2 * (d : ℝ) ≤ D^2 := by
    rw [← Real.sq_sqrt hd'.le, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hD 2
  have hexp := (div_le_iff₀ (by positivity : 0 < (4 : ℝ)^d)).mp
    ((term_lower_aux d k z).trans hB)
  have hlog : (k : ℝ) * D * D ≤ C * (k : ℝ)^2 + d * Real.log 4 := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    exact hexp
  have h1 := mul_lt_mul_of_pos_right hcoef hd'
  have h2 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (k : ℝ))
  nlinarith only [hdL', hlog, h1, h2]
