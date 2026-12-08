import OMAStatements.S_oeis_a401355

open OMA.S_oeis_a401355

theorem OMA.aux_fract (v : ℝ) : Int.fract (v - 3) = Int.fract v := by
  have : (v - 3 : ℝ) = v - ((3 : ℤ) : ℝ) := by norm_num
  rw [this, Int.fract_sub_intCast]

theorem OMA.aux_s (v : ℝ) : (GenContFract.of v).s = (GenContFract.of (v - 3)).s := by
  apply Stream'.Seq.ext
  intro n
  cases n with
  | zero =>
    rw [GenContFract.of_s_head_aux, GenContFract.of_s_head_aux]
    simp [GenContFract.IntFractPair.stream, GenContFract.IntFractPair.of]
  | succ n =>
    rw [GenContFract.of_s_succ, GenContFract.of_s_succ, OMA.aux_fract]

theorem OMA.aux_h (v : ℝ) : (GenContFract.of v).h = (GenContFract.of (v - 3)).h + 3 := by
  rw [GenContFract.of_h_eq_floor, GenContFract.of_h_eq_floor]
  have : (v - 3 : ℝ) = v - ((3 : ℤ) : ℝ) := by norm_num
  rw [this, Int.floor_sub_intCast]
  push_cast
  ring

theorem OMA.aux_conts (g g' : GenContFract ℝ) (hs : g.s = g'.s) (hh : g.h = g'.h + 3) (n : ℕ) :
    ((g.contsAux n).b = (g'.contsAux n).b ∧
      (g.contsAux n).a = (g'.contsAux n).a + 3 * (g'.contsAux n).b) ∧
    ((g.contsAux (n + 1)).b = (g'.contsAux (n + 1)).b ∧
      (g.contsAux (n + 1)).a = (g'.contsAux (n + 1)).a + 3 * (g'.contsAux (n + 1)).b) := by
  induction n with
  | zero => simp [GenContFract.contsAux, hh]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ih
    show (g.contsAux (n + 2)).b = (g'.contsAux (n + 2)).b ∧
      (g.contsAux (n + 2)).a = (g'.contsAux (n + 2)).a + 3 * (g'.contsAux (n + 2)).b
    simp only [GenContFract.contsAux, hs]
    cases hgp : g'.s.get? n with
    | none => exact ⟨h3, h4⟩
    | some gp =>
      simp only [GenContFract.nextConts, GenContFract.nextNum, GenContFract.nextDen, h1, h2, h3, h4]
      constructor
      · trivial
      · ring

theorem OMA.solution : type_of% @OMA.S_oeis_a401355.main := by
  have h1 : Real.logb 2 9 - 3 = Real.logb 2 (9 / 8) := by
    rw [Real.logb_div (by norm_num) (by norm_num)]
    have : Real.logb 2 8 = 3 := by
      have : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
      rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [this]
  have hs : cf9.s = cf98.s := by
    unfold cf9 cf98
    rw [← h1]
    exact OMA.aux_s _
  have hh : cf9.h = cf98.h + 3 := by
    unfold cf9 cf98
    rw [← h1]
    exact OMA.aux_h _
  refine ⟨h1, ⟨hs, hh⟩, ?_, ?_⟩
  · intro n
    exact ((OMA.aux_conts cf9 cf98 hs hh n).2.1).symm
  · intro n
    have h := (OMA.aux_conts cf9 cf98 hs hh n).2
    show (cf9.nums n - 3 * cf9.dens n) / cf9.dens n = cf98.nums n / cf98.dens n
    have e1 : cf9.nums n = (cf9.contsAux (n + 1)).a := rfl
    have e2 : cf9.dens n = (cf9.contsAux (n + 1)).b := rfl
    have e3 : cf98.nums n = (cf98.contsAux (n + 1)).a := rfl
    have e4 : cf98.dens n = (cf98.contsAux (n + 1)).b := rfl
    rw [e1, e2, e3, e4, h.1, h.2]
    congr 1
    ring
