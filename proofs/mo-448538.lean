import OMAStatements.S_mo_448538

open OMA.S_mo_448538 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448538.main) := by
  classical
  rintro ⟨B, hB⟩
  let N := B 2
  let e : ℝ := (1 / 2 : ℝ) ^ (N + 1)
  have he : 0 < e := by dsimp [e]; positivity
  have he' : e < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero N)
  have ha : 0 < 4 * (1 - e) := by linarith
  let p : Polynomial ℝ :=
    C (4 * (1 - e)) * X ^ 2 + C (-(4 * (1 - e))) * X + C 1
  have hdeg : p.natDegree = 2 := by
    apply natDegree_quadratic
    exact ha.ne'
  have hv (x : ℝ) : p.eval x = (1 - e) * (2 * x - 1) ^ 2 + e := by
    simp only [p, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    ring
  have hdiff (x : ℝ) : 1 - p.eval x = 4 * (1 - e) * x * (1 - x) := by
    rw [hv]
    ring
  have hp (x : ℝ) : 0 < p.eval x := by
    rw [hv]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (sq_nonneg _)) he
  obtain ⟨n, hn, b, hb, hform⟩ := hB p (by
    intro x hx
    refine ⟨(hp x).le, ?_⟩
    have hx' := mul_nonneg (mul_nonneg ha.le hx.1) (sub_nonneg.mpr hx.2)
    linarith [hdiff x]) (by
    intro x hx
    refine ⟨hp x, ?_⟩
    have hx' := mul_pos (mul_pos ha hx.1) (sub_pos.mpr hx.2)
    linarith [hdiff x])
  rw [hdeg] at hn
  have hf (x : ℝ) : p.eval x = ∑ k : Fin (n + 1),
      b k * (n.choose k.val : ℝ) * x ^ k.val * (1 - x) ^ (n - k.val) := by
    rw [hform]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
  have hz : p.eval 0 = 1 := by rw [hv]; ring
  have hb0 : b 0 = 1 := by
    have h := hf 0
    rw [hz, Fin.sum_univ_succ] at h
    simpa using h.symm
  let t (k : Fin (n + 1)) : ℝ :=
    b k * (n.choose k.val : ℝ) * (1 / 2 : ℝ) ^ k.val *
      (1 - (1 / 2 : ℝ)) ^ (n - k.val)
  have ht (k : Fin (n + 1)) : 0 ≤ t k := by
    have := (hb k).1
    dsimp [t]
    positivity
  have hlow : t 0 ≤ ∑ k, t k :=
    Finset.single_le_sum (fun k _ => ht k) (Finset.mem_univ _)
  have ht0 : t 0 = (1 / 2 : ℝ) ^ n := by norm_num [t, hb0]
  have hsum : p.eval (1 / 2) = ∑ k, t k := hf _
  rw [ht0, ← hsum, hv] at hlow
  norm_num at hlow
  have hmon : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hlt : e < (1 / 2 : ℝ) ^ N := by
    dsimp [e]
    rw [pow_succ]
    have hpos : 0 < (1 / 2 : ℝ) ^ N := by positivity
    linarith
  linarith
