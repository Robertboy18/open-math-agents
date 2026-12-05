import OMAStatements.S_mo_201780

open OMA.S_mo_201780

lemma mo201780_g_iff (x : ℝ) : g x ≤ 0 ↔ x ≤ 0 := by
  unfold g
  constructor
  · intro h
    by_contra hx
    push Not at hx
    have : 0 < x * ((x - 4)^2 + 6) := by positivity
    linarith
  · intro h
    have : 0 ≤ (-x) * ((x - 4)^2 + 6) := by
      have : 0 ≤ -x := by linarith
      positivity
    linarith

lemma mo201780_pen_nonpos (x : ℝ) (h : x ≤ 0) : penalized x = -x := by
  unfold penalized
  rw [max_eq_left ((mo201780_g_iff x).2 h)]; ring

lemma mo201780_pen_pos (x : ℝ) (h : 0 < x) : penalized x = x * ((x - 4)^2 + 5) := by
  have hg : 0 ≤ g x := by
    by_contra hh
    push Not at hh
    have := (mo201780_g_iff x).1 hh.le
    linarith
  unfold penalized
  rw [max_eq_right hg]; unfold g; ring

lemma mo201780_pen_nonneg (x : ℝ) : 0 ≤ penalized x := by
  rcases le_or_gt x 0 with h | h
  · rw [mo201780_pen_nonpos x h]; linarith
  · rw [mo201780_pen_pos x h]; positivity

lemma mo201780_pen_eq_zero (x : ℝ) (h : penalized x ≤ 0) : x = 0 := by
  rcases le_or_gt x 0 with h' | h'
  · rw [mo201780_pen_nonpos x h'] at h; linarith
  · rw [mo201780_pen_pos x h'] at h
    have : 0 < x * ((x - 4)^2 + 5) := by positivity
    linarith

lemma mo201780_feas_zero : feasible 0 := by
  refine ⟨by norm_num, ?_⟩
  exact (mo201780_g_iff 0).2 le_rfl

lemma mo201780_glob1 (x : ℝ) : GlobalMin (fun t => -t) feasible x ↔ x = 0 := by
  constructor
  · rintro ⟨⟨_, h2⟩, h⟩
    have h0 := h 0 mo201780_feas_zero
    have := (mo201780_g_iff x).1 h2
    simp only at h0
    linarith
  · rintro rfl
    refine ⟨mo201780_feas_zero, ?_⟩
    intro y hy
    have := (mo201780_g_iff y).1 hy.2
    simp only
    linarith

lemma mo201780_glob2 (x : ℝ) : GlobalMin penalized (fun t => -1 ≤ t) x ↔ x = 0 := by
  have hp0 : penalized 0 = 0 := by rw [mo201780_pen_nonpos 0 le_rfl]; ring
  constructor
  · rintro ⟨_, h⟩
    have h0 := h 0 (by norm_num)
    rw [hp0] at h0
    exact mo201780_pen_eq_zero x h0
  · rintro rfl
    refine ⟨by norm_num, ?_⟩
    intro y _
    rw [hp0]; exact mo201780_pen_nonneg y

theorem OMA.solution : type_of% @OMA.S_mo_201780.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨⟨h1, h2⟩, ε, hε, h⟩
    rw [mo201780_glob1]
    have hx := (mo201780_g_iff x).1 h2
    by_contra hne
    have hlt : x < 0 := lt_of_le_of_ne hx hne
    have hy1 : x < min 0 (x + ε / 2) := lt_min hlt (by linarith)
    have hy2 : min 0 (x + ε / 2) ≤ x + ε / 2 := min_le_right _ _
    have hy0 : min 0 (x + ε / 2) ≤ 0 := min_le_left _ _
    have := h (min 0 (x + ε / 2)) ⟨by linarith, (mo201780_g_iff _).2 hy0⟩
      (by rw [abs_lt]; constructor <;> linarith)
    simp only at this
    linarith
  · intro x
    rw [mo201780_glob1, mo201780_glob2]
  · refine ⟨3, by norm_num, ?_, 1, one_pos, ?_⟩
    · rw [mo201780_glob2]; norm_num
    · intro y _ hne hy
      rw [abs_lt] at hy
      rw [mo201780_pen_pos 3 (by norm_num), mo201780_pen_pos y (by linarith)]
      have h1 : 0 < (y - 3)^2 := by
        have : y - 3 ≠ 0 := sub_ne_zero.2 hne
        positivity
      have h2 : 0 < (y - 3)^2 * (y - 2) := mul_pos h1 (by linarith)
      nlinarith
