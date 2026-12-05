import OMAStatements.S_mo_334027

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334027.main) := by
  intro h
  have hrep : ∀ x : ℝ, OMA.S_mo_334027.rep 0 (fun _ => (1 : ℝ)) x = x := by
    intro x
    simp [OMA.S_mo_334027.rep]
  have key := h {y : ℝ | y ≠ 0} isOpen_ne 0 (fun _ => (1 : ℝ))
    (MeasureTheory.integrableOn_const (by simp))
    (by
      apply MeasureTheory.ae_restrict_of_ae
      have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by
        rw [MeasureTheory.ae_iff]
        simp
      filter_upwards [h0] with x hx
      rw [hrep]
      exact hx)
  have h1 := key.1
  rw [hrep] at h1
  exact h1 rfl
