import OMAStatements.S_mo_335960

lemma OMA.aux_mo_335960 (a x F : ℝ) (ha : 0 ≤ a) (hx : 2 ≤ x) (hF : 0 < F) :
    1/F * ((a+4-(a+2)/x)-1)/((a+1)*(a+4-(a+2)/x)+1-(a+1)) =
      1/((a+2)*F) + 1/((a+2)*F) * (x-1)/((a+2)*x+1-(a+2)) := by
  have hx0 : 0 < x := by linarith
  have hD2 : 0 < (a+2)*x+1-(a+2) := by nlinarith
  have h1 : (a+1)*(a+4-(a+2)/x)+1-(a+1) = (a+2)*((a+2)*x+1-(a+2))/x := by
    field_simp
    ring
  have h2 : (a+4-(a+2)/x)-1 = ((a+3)*x-(a+2))/x := by
    field_simp
    ring
  rw [h1, h2]
  have ha2 : 0 < a+2 := by linarith
  generalize hDe : (a+2)*x+1-(a+2) = D at hD2
  field_simp
  rw [← hDe]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_335960.main := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have hx0 : 0 < x := by linarith
    simp [OMA.S_mo_335960.fraction, OMA.S_mo_335960.partialSum, Finset.sum_range_succ]
    field_simp
    ring
  | succ n ih =>
    intro x hx
    have hx0 : 0 < x := by linarith
    have hy : 2 ≤ (n:ℝ)+4-((n:ℝ)+2)/x := by
      have : ((n:ℝ)+2)/x ≤ (n:ℝ)+2 := by
        rw [div_le_iff₀ hx0]
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      linarith
    have hF : (0:ℝ) < ((n+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n+1)
    have key := OMA.aux_mo_335960 (n:ℝ) x _ (Nat.cast_nonneg n) hx hF
    have hS : OMA.S_mo_335960.partialSum (n+1+1) = OMA.S_mo_335960.partialSum (n+1)
        + 1/(((n:ℝ)+2) * ((n+1).factorial : ℝ)) := by
      unfold OMA.S_mo_335960.partialSum
      rw [Finset.sum_range_succ _ (n+1+1), Nat.factorial_succ (n+1)]
      push_cast
      ring
    have hfac : (((n+1+1).factorial : ℕ) : ℝ) = ((n:ℝ)+2) * ((n+1).factorial : ℝ) := by
      rw [Nat.factorial_succ (n+1)]
      push_cast
      ring
    show OMA.S_mo_335960.fraction n ((n : ℝ)+4-((n : ℝ)+2)/x) = _
    rw [ih _ hy, hS, hfac]
    have e1 : (((n+1:ℕ):ℝ)) = (n:ℝ)+1 := by push_cast; ring
    have e2 : (((n+1+1:ℕ):ℝ)) = (n:ℝ)+2 := by push_cast; ring
    rw [e1, e2, add_assoc, ← key]
