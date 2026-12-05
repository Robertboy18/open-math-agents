import OMAStatements.S_mo_38992

open OMA.S_mo_38992

lemma mo38992_append (l k : List (ℕ × ℕ)) :
    total (l ++ k) = total l + total k := by
  simp [total]

lemma mo38992_fork (a : ℕ) : total (fork a) = 1 := by
  by_cases ha : a = 0
  · subst a
    norm_num [fork, total]
  · have e : 1+1+2*a = 2*((a+2)-1) := by omega
    have h : (a : ℚ) + 1 ≠ 0 := by positivity
    simp [fork, ha, total, e, h]

lemma mo38992_half (a : ℕ) :
    ((1+a : ℕ) : ℚ) / ((2*(a+1) : ℕ) : ℚ) = 1/2 := by
  push_cast
  have h : (a : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  <;> ring

def mo38992_pair : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 1)
  | (s,h) :: l =>
    (s * (mo38992_pair l).2 + (mo38992_pair l).1 * h, h * (mo38992_pair l).2)

lemma mo38992_eval (l : List (ℕ × ℕ)) (hd : (mo38992_pair l).2 ≠ 0) :
    total l = ((mo38992_pair l).1 : ℚ) / (mo38992_pair l).2 := by
  induction l with
  | nil => norm_num [total, mo38992_pair]
  | cons x l ih =>
    rcases x with ⟨s,h⟩
    change h * (mo38992_pair l).2 ≠ 0 at hd
    have hh : h ≠ 0 := left_ne_zero_of_mul hd
    have hl : (mo38992_pair l).2 ≠ 0 := right_ne_zero_of_mul hd
    change (s : ℚ) / h + total l =
      ((s * (mo38992_pair l).2 + (mo38992_pair l).1 * h : ℕ) : ℚ) /
      ((h * (mo38992_pair l).2 : ℕ) : ℚ)
    rw [ih hl]
    push_cast
    have hh' : (h : ℚ) ≠ 0 := by exact_mod_cast hh
    have hl' : ((mo38992_pair l).2 : ℚ) ≠ 0 := by exact_mod_cast hl
    field_simp

lemma mo38992_check (x : Mark)
    (c : eligible x → (mo38992_pair (parts x)).2 ≠ 0 ∧
      (mo38992_pair (parts x)).1 = selectedLabel x * (mo38992_pair (parts x)).2) :
    eligible x → total (parts x) = selectedLabel x := by
  intro he
  obtain ⟨hd,hn⟩ := c he
  rw [mo38992_eval _ hd, hn, Nat.cast_mul]
  simp [hd]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_38992.main := by
  intro x
  cases x with
  | Binter a b =>
    intro _
    have h : (b : ℚ) + 1 ≠ 0 := by positivity
    have hh : 2 * ((b : ℚ) + 1) ≠ 0 := by positivity
    rw [parts, mo38992_append, mo38992_fork]
    norm_num [total, selectedLabel, h, hh]
  | Bend a =>
    intro _
    simpa [parts, selectedLabel] using mo38992_fork a
  | Cinter a b =>
    intro _
    simp only [parts, total, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, mo38992_half, selectedLabel]
    <;> norm_num
  | Dinter a b =>
    intro _
    rw [parts, mo38992_append, mo38992_fork, mo38992_fork]
    norm_num [selectedLabel]
  | Ecentre t =>
    apply mo38992_check
    fin_cases t <;> unfold eligible <;> decide
  | Earm t a p =>
    apply mo38992_check
    fin_cases t <;> fin_cases a <;> fin_cases p <;> unfold eligible <;> decide
  | F p =>
    apply mo38992_check
    fin_cases p <;> unfold eligible <;> decide
  | G p =>
    apply mo38992_check
    fin_cases p <;> unfold eligible <;> decide
