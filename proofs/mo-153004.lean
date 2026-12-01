import OMAStatements.S_mo_153004

open MeasureTheory Set
open scoped ENNReal
open OMA.S_mo_153004

lemma kernel_box_bound (n : ℝ) (hn : 0 < n) :
    ENNReal.ofReal (n / (5 * Real.pi)) ≤
      ∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ (univ : Set ℝ),
        ENNReal.ofReal (p.1 / (Real.pi * (p.2^2 + p.1^2))) := by
  let s := Icc n (2*n) ×ˢ Icc 0 n
  have hs : MeasurableSet s := measurableSet_Icc.prod measurableSet_Icc
  have hsub : s ⊆ Ioi 0 ×ˢ (univ : Set ℝ) :=
    fun p hp => ⟨lt_of_lt_of_le hn hp.1.1, mem_univ _⟩
  have hvol : volume s = ENNReal.ofReal n * ENNReal.ofReal n := by
    dsimp [s]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    simp [show 2*n-n = n by ring]
  let c := 1 / (5 * Real.pi * n)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  calc
    ENNReal.ofReal (n / (5 * Real.pi)) =
        ∫⁻ _ : ℝ × ℝ in s, ENNReal.ofReal c := by
      rw [setLIntegral_const, hvol, ← mul_assoc, ← ENNReal.ofReal_mul hc,
        ← ENNReal.ofReal_mul (mul_nonneg hc hn.le)]
      congr 1
      dsimp [c]
      field_simp [Real.pi_ne_zero, hn.ne']
    _ ≤ ∫⁻ p : ℝ × ℝ in s, ENNReal.ofReal (p.1 / (Real.pi * (p.2^2 + p.1^2))) := by
      apply setLIntegral_mono' hs
      intro p hp
      obtain ⟨⟨ha, hb⟩, ⟨hd, he⟩⟩ := hp
      have hpos : 0 < p.1 := hn.trans_le ha
      have hsq : p.2^2 + p.1^2 ≤ 5*n^2 := by
        nlinarith only [pow_le_pow_left₀ hd he 2, pow_le_pow_left₀ hpos.le hb 2]
      apply ENNReal.ofReal_le_ofReal
      dsimp [c]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      calc
        1 * (Real.pi * (p.2^2 + p.1^2)) ≤ Real.pi * (5*n^2) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
        _ = n * (5 * Real.pi * n) := by ring
        _ ≤ p.1 * (5 * Real.pi * n) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ ≤ _ := lintegral_mono_set hsub

theorem OMA.solution : type_of% @OMA.S_mo_153004.main := by
  constructor
  · intro x y hy
    have h : 0 < x^2 + y^2 := by positivity
    have ha := ((((hasDerivAt_id' (0 : ℝ)).const_add y).pow 2).const_add (x^2)).log
      (by simpa using h.ne')
    have hb := ((((hasDerivAt_id' (0 : ℝ)).const_sub y).pow 2).const_add (x^2)).log
      (by simpa using h.ne')
    have hc := (ha.sub hb).div_const (4 * Real.pi)
    change HasDerivAt (green x y)
      (((2 : ℝ) * (y + 0) ^ (2 - 1 : ℕ) * 1 / (x^2 + (y + 0)^2) -
        2 * (y - 0) ^ (2 - 1 : ℕ) * (-1) / (x^2 + (y - 0)^2)) / (4 * Real.pi)) 0 at hc
    norm_num at hc
    convert hc using 1 <;> try rfl
    field_simp [h.ne', Real.pi_ne_zero] <;> ring
  · apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    let n : ℝ := ((r : ℝ) + 1) * (5 * Real.pi)
    have hn : 0 < n := by dsimp [n]; positivity
    apply le_trans _ (kernel_box_bound n hn)
    rw [ENNReal.coe_nnreal_eq]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (by positivity)).2
    dsimp [n]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
