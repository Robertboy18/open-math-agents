import OMAStatements.S_mo_401389

open OMA.S_mo_401389 in
lemma mo401389_h2 (n : ℕ) (x : ℝ) :
    hermite (n + 2) x = 2 * x * hermite (n + 1) x - 2 * ((n : ℝ) + 1) * hermite n x := by
  rw [hermite]; push_cast; ring

open OMA.S_mo_401389 in
lemma mo401389_b0 (x y : ℝ) : boundary 0 x y = 1 := by
  unfold boundary
  split_ifs with h
  · simp [hermite]
  · have : x - y ≠ 0 := sub_ne_zero.mpr h
    simp only [hermite, Nat.factorial]
    field_simp
    ring

open OMA.S_mo_401389 in
lemma mo401389_step (n : ℕ) (x y : ℝ) :
    boundary (n + 1) x y = boundary n x y +
      hermite (n + 1) x * hermite (n + 1) y / (2 ^ (n + 1) * ((n + 1).factorial : ℝ)) := by
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold boundary
  split_ifs with h
  · subst h
    rcases n with _ | m
    · simp [hermite, Nat.factorial]
      ring
    · have hm : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hm2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      have e1 : m + 1 + 1 - 1 = m + 1 := rfl
      have e2 : m + 1 - 1 = m := rfl
      rw [e1, e2, show m + 1 + 1 + 1 = (m + 1) + 2 from rfl, mo401389_h2 (m + 1) x,
        show m + 1 + 1 = m + 2 from rfl, mo401389_h2 m x]
      simp only [Nat.factorial_succ]
      push_cast
      field_simp
      ring
  · have hxy : x - y ≠ 0 := sub_ne_zero.mpr h
    rw [show n + 1 + 1 = n + 2 from rfl, mo401389_h2 n x, mo401389_h2 n y]
    simp only [Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem OMA.solution : type_of% @OMA.S_mo_401389.main := by
  intro N x y t
  induction N with
  | zero => simp [mo401389_b0, OMA.S_mo_401389.hermite]
  | succ N ih =>
    rw [Finset.sum_range_succ _ (N + 1), ih, Finset.sum_range_succ _ N, mo401389_step]
    ring
