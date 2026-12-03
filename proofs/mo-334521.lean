import OMAStatements.S_mo_334521

lemma OMA.S_mo_334521.osc_shift (f : ℝ → ℂ) (l x : ℝ) :
    OMA.S_mo_334521.osc f l x = OMA.S_mo_334521.osc f 0 (x + l) := by
  unfold OMA.S_mo_334521.osc
  congr 1
  funext y
  have h : y * x + l * y = y * (x + l) + 0 * y := by ring
  rw [h]

theorem OMA.solution : type_of% @OMA.S_mo_334521.main := by
  intro f l
  simp only [OMA.S_mo_334521.osc_shift f l]
  exact MeasureTheory.integral_add_right_eq_self (fun x => ‖OMA.S_mo_334521.osc f 0 x‖) l
