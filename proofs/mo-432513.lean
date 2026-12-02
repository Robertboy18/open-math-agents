import OMAStatements.S_mo_432513

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_432513.main := by
  intro Ω _ μ _ M X hInd hMeas hLaw times b
  classical
  let A : Set (ℕ → ℝ) := {x | ∀ t ∈ times, b t < x t}
  have hA : MeasurableSet A := by
    have heq : A = ⋂ t ∈ times, {x : ℕ → ℝ | b t < x t} := by
      ext x
      simp [A]
    rw [heq]
    exact times.measurableSet_biInter fun t _ =>
      measurableSet_lt measurable_const (measurable_pi_apply t)
  let E := fun i : Fin (M + 1) => X i ⁻¹' A
  have hevent : {ω | ∀ t ∈ times, b t < Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin (M + 1) => X i ω t)} = ⋂ i, E i := by
    ext ω
    simp only [Set.mem_setOf_eq, Finset.lt_inf'_iff, Finset.mem_univ, forall_const,
      Set.mem_iInter, E, Set.mem_preimage, A]
    constructor
    · intro h i t ht
      exact h t ht i
    · intro h t ht i
      exact h i t ht
  have hEi (i : Fin (M + 1)) : μ (E i) = μ (E 0) := by
    change μ (X i ⁻¹' A) = μ (X 0 ⁻¹' A)
    rw [← Measure.map_apply (hMeas i) hA, ← Measure.map_apply (hMeas 0) hA, hLaw i]
  rw [hevent]
  calc
    μ (⋂ i, E i) = ∏ i, μ (E i) :=
      hInd.meas_iInter fun i => ⟨A, hA, rfl⟩
    _ = ∏ _i : Fin (M + 1), μ (E 0) := Finset.prod_congr rfl fun i _ => hEi i
    _ = μ (E 0) ^ (M + 1) := by simp
