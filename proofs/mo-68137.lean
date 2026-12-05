import OMAStatements.S_mo_68137

open OMA.S_mo_68137

lemma mo68137_second (e : ℝ) : second e = ![0,-e,e] := by
  ext i; fin_cases i <;> simp [second, a, b, dot]

lemma mo68137_firstSub (e : ℝ) : firstSub e = ![0,-e,0] := by
  ext i; fin_cases i <;> simp [firstSub, a, c, dot]

lemma mo68137_classical (e : ℝ) : classical e = ![0,-e,0] := by
  have h0 : dot (second e) c = 0 := by
    rw [mo68137_second]; simp [dot, c]
  rw [classical, h0, mo68137_firstSub]; simp

lemma mo68137_ss (e : ℝ) : dot (second e) (second e) = 2 * e ^ 2 := by
  rw [mo68137_second]; simp [dot]; ring

lemma mo68137_modified (e : ℝ) (he : e ≠ 0) : modified e = ![0,-e/2,-e/2] := by
  have h1 : dot (second e) (firstSub e) = e ^ 2 := by
    rw [mo68137_second, mo68137_firstSub]; simp [dot]; ring
  have h2 : dot (second e) (firstSub e) / dot (second e) (second e) = 1 / 2 := by
    rw [h1, mo68137_ss]; field_simp
  rw [modified, h2, mo68137_firstSub, mo68137_second]
  ext i; fin_cases i <;> simp <;> ring

lemma mo68137_aa (e : ℝ) : dot (a e) (a e) = 1 + e ^ 2 := by
  simp [dot, a]; ring

lemma mo68137_part1 (e : ℝ) (he : 0 < e) :
    second e = ![0,-e,e] ∧ classical e = ![0,-e,0] ∧
    modified e = ![0,-e/2,-e/2] ∧
    second e ≠ 0 ∧ classical e ≠ 0 ∧ modified e ≠ 0 ∧
    angleError (second e) (classical e) = 1/2 ∧
    dot (second e) (modified e) = 0 ∧
    angleError (a e) (second e) ≤ e^2 ∧
    angleError (a e) (modified e) ≤ e^2 := by
  have hne : e ≠ 0 := he.ne'
  have hs := mo68137_second e
  have hc := mo68137_classical e
  have hm := mo68137_modified e hne
  refine ⟨hs, hc, hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 1
    rw [hs] at this; simp at this; exact hne this
  · intro h
    have := congrFun h 1
    rw [hc] at this; simp at this; exact hne this
  · intro h
    have := congrFun h 1
    rw [hm] at this; simp at this; exact hne this
  · rw [angleError, hs, hc]; simp [dot]; field_simp; ring
  · rw [hs, hm]; simp [dot]
  · rw [angleError, hs]; simp [dot, a]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg e, pow_pos he 2, pow_pos he 4]
  · rw [angleError, hm]; simp [dot, a]
    have hd : (1 + e * e) * (-e / 2 * (-e / 2) + -e / 2 * (-e / 2)) = (1 + e ^ 2) * (e ^ 2 / 2) := by ring
    rw [hd, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg e, pow_pos he 2, pow_pos he 4]

theorem OMA.solution : type_of% @OMA.S_mo_68137.main := by
  refine ⟨fun e he => mo68137_part1 e he, ?_⟩
  intro δ hδ
  set e : ℝ := min δ 1 / 2 with he_def
  have he : 0 < e := by positivity
  have hm1 : min δ 1 ≤ 1 := min_le_right _ _
  have hmd : min δ 1 ≤ δ := min_le_left _ _
  have hmpos : 0 < min δ 1 := lt_min hδ one_pos
  have he1 : e ≤ 1 / 2 := by rw [he_def]; linarith
  have he2 : e ^ 2 < δ := by
    have : e ^ 2 ≤ e * (1 / 2) := by rw [sq]; exact mul_le_mul_of_nonneg_left he1 he.le
    have : e < min δ 1 := by rw [he_def]; linarith
    nlinarith
  obtain ⟨_, _, _, _, _, _, h7, h8, h9, h10⟩ := mo68137_part1 e he
  refine ⟨e, he, ?_, h7, ?_, lt_of_le_of_lt h9 he2, lt_of_le_of_lt h10 he2⟩
  · rw [mo68137_aa]; rw [show 1 + e ^ 2 - 1 = e ^ 2 by ring, abs_of_nonneg (by positivity)]; exact he2
  · rw [angleError, h8]; simp
