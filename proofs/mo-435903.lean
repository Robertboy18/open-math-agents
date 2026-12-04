import OMAStatements.S_mo_435903

def OMA.auxA : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![1,0,0;0,0,0;0,0,1], !![0,0,0;0,1,0;0,0,1]]

def OMA.auxB : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![2,0;0,2], !![1,0;0,1]]

lemma OMA.aux_loss (X : Matrix (Fin 2) (Fin 3) ℝ) (Y : Matrix (Fin 3) (Fin 2) ℝ) :
    OMA.S_mo_435903.loss OMA.auxA OMA.auxB X Y =
      (X 0 0 * Y 0 0 + X 0 2 * Y 2 0 - 2) ^ 2 + (X 0 0 * Y 0 1 + X 0 2 * Y 2 1) ^ 2 +
      (X 1 0 * Y 0 0 + X 1 2 * Y 2 0) ^ 2 + (X 1 0 * Y 0 1 + X 1 2 * Y 2 1 - 2) ^ 2 +
      (X 0 1 * Y 1 0 + X 0 2 * Y 2 0 - 1) ^ 2 + (X 0 1 * Y 1 1 + X 0 2 * Y 2 1) ^ 2 +
      (X 1 1 * Y 1 0 + X 1 2 * Y 2 0) ^ 2 + (X 1 1 * Y 1 1 + X 1 2 * Y 2 1 - 1) ^ 2 := by
  simp [OMA.S_mo_435903.loss, OMA.auxA, OMA.auxB, Fin.sum_univ_succ, Matrix.mul_apply]
  ring

lemma OMA.aux_sq (a b c d e f g h : ℝ)
    (H : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 := by
  have ha := sq_nonneg a
  have hb := sq_nonneg b
  have hc := sq_nonneg c
  have hd := sq_nonneg d
  have he := sq_nonneg e
  have hf := sq_nonneg f
  have hg := sq_nonneg g
  have hh := sq_nonneg h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith)

lemma OMA.aux_ne (X : Matrix (Fin 2) (Fin 3) ℝ) (Y : Matrix (Fin 3) (Fin 2) ℝ) :
    OMA.S_mo_435903.loss OMA.auxA OMA.auxB X Y ≠ 0 := by
  rw [OMA.aux_loss]
  intro h
  replace h := OMA.aux_sq _ _ _ _ _ _ _ _ h
  have e1 : X 0 0 * Y 0 0 + X 0 2 * Y 2 0 - 2 = 0 := h.1
  have e2 : X 0 0 * Y 0 1 + X 0 2 * Y 2 1 = 0 := h.2.1
  have e3 : X 1 0 * Y 0 0 + X 1 2 * Y 2 0 = 0 := h.2.2.1
  have e4 : X 1 0 * Y 0 1 + X 1 2 * Y 2 1 - 2 = 0 := h.2.2.2.1
  have e5 : X 0 1 * Y 1 0 + X 0 2 * Y 2 0 - 1 = 0 := h.2.2.2.2.1
  have e6 : X 0 1 * Y 1 1 + X 0 2 * Y 2 1 = 0 := h.2.2.2.2.2.1
  have e7 : X 1 1 * Y 1 0 + X 1 2 * Y 2 0 = 0 := h.2.2.2.2.2.2.1
  have e8 : X 1 1 * Y 1 1 + X 1 2 * Y 2 1 - 1 = 0 := h.2.2.2.2.2.2.2
  have h1 : (2 - X 0 2 * Y 2 0) * (2 - X 1 2 * Y 2 1) = (X 0 2 * Y 2 1) * (X 1 2 * Y 2 0) := by
    have a1 : 2 - X 0 2 * Y 2 0 = X 0 0 * Y 0 0 := by linarith
    have a2 : 2 - X 1 2 * Y 2 1 = X 1 0 * Y 0 1 := by linarith
    have a3 : X 0 2 * Y 2 1 = -(X 0 0 * Y 0 1) := by linarith
    have a4 : X 1 2 * Y 2 0 = -(X 1 0 * Y 0 0) := by linarith
    rw [a1, a2, a3, a4]; ring
  have h2 : (1 - X 0 2 * Y 2 0) * (1 - X 1 2 * Y 2 1) = (X 0 2 * Y 2 1) * (X 1 2 * Y 2 0) := by
    have a1 : 1 - X 0 2 * Y 2 0 = X 0 1 * Y 1 0 := by linarith
    have a2 : 1 - X 1 2 * Y 2 1 = X 1 1 * Y 1 1 := by linarith
    have a3 : X 0 2 * Y 2 1 = -(X 0 1 * Y 1 1) := by linarith
    have a4 : X 1 2 * Y 2 0 = -(X 1 1 * Y 1 0) := by linarith
    rw [a1, a2, a3, a4]; ring
  have : (0:ℝ) = 1 := by linear_combination -(h1 - 2 * h2) / 2
  norm_num at this

theorem OMA.solution : type_of% @OMA.S_mo_435903.main := by
  refine ⟨2, 3, 2, 2, OMA.auxA, OMA.auxB, ?_, ?_⟩
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [OMA.auxA]
  · rintro ⟨X, Y, h⟩
    have hne := OMA.aux_ne X Y
    have hnn : 0 ≤ OMA.S_mo_435903.loss OMA.auxA OMA.auxB X Y := by
      rw [OMA.aux_loss]; positivity
    have hpos : 0 < OMA.S_mo_435903.loss OMA.auxA OMA.auxB X Y := lt_of_le_of_ne hnn (Ne.symm hne)
    generalize OMA.S_mo_435903.loss OMA.auxA OMA.auxB X Y = L at h hpos
    have hL1 : 0 < L + 1 := by linarith
    have he : 0 < L / (L + 1) := div_pos hpos hL1
    have he1 : L / (L + 1) < 1 := by rw [div_lt_one hL1]; linarith
    have heL : L / (L + 1) < L := by rw [div_lt_iff₀ hL1]; nlinarith
    generalize L / (L + 1) = e at he he1 heL
    have hne : e ≠ 0 := ne_of_gt he
    have key := h !![1, 0, 1; 2 / e, 1, -(2 / e)] !![1, e; 2 / e, 1; 1, 0]
    rw [OMA.aux_loss] at key
    simp at key
    have h3 : (1 * e) ^ 2 + (2 / e + -(2 / e)) ^ 2 + (2 / e * e - 2) ^ 2 + (2 / e + -(2 / e)) ^ 2 = e ^ 2 := by
      field_simp; ring
    nlinarith
