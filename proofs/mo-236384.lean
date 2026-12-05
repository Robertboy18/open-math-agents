import OMAStatements.S_mo_236384

open Complex

lemma pair_not_spec (r : ℝ) : r ∉ spectrum ℝ ((I, -I) : ℂ × ℂ) := by
  rw [spectrum.notMem_iff, Prod.isUnit_iff]
  change IsUnit ((r : ℂ) - I) ∧ IsUnit ((r : ℂ) - -I)
  constructor
  · apply isUnit_iff_ne_zero.mpr
    intro h
    have he := congrArg Complex.im (sub_eq_zero.mp h)
    norm_num at he
  · apply isUnit_iff_ne_zero.mpr
    intro h
    have he := congrArg Complex.im (sub_eq_zero.mp h)
    norm_num at he

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_236384.main) := by
  intro hall
  let s : ℂ × ℂ → ℂ × ℂ := fun x => (star x.2, star x.1)
  have hs : ∀ x, s (s x) = x := by
    rintro ⟨u, v⟩
    simp [s]
  have hadd : ∀ x y, s (x + y) = s x + s y := by
    intro x y
    apply Prod.ext <;> simp [s, star_add]
  have hmul : ∀ x y, s (x * y) = s y * s x := by
    intro x y
    apply Prod.ext <;> simp [s, star_mul, mul_comm]
  have hsmul : ∀ (c : ℂ) x, s (c • x) = star c • s x := by
    intro c x
    apply Prod.ext <;> simp [s, smul_eq_mul, star_mul, mul_comm]
  have hnorm : ∀ x, ‖s x‖ = ‖x‖ := by
    intro x
    simp [s, Prod.norm_def, max_comm]
  have hfix : s (I, -I) = (I, -I) := by
    simp [s]
  obtain ⟨φ, _, _⟩ := hall (ℂ × ℂ) s hs hadd hmul hsmul hnorm (I, -I) hfix
  apply (one_ne_zero : (1 : ℂ × ℂ) ≠ 0)
  rw [← φ.map_one, ← φ.map_zero]
  apply congrArg φ
  apply ContinuousMap.ext
  intro x
  exact False.elim (pair_not_spec x.val x.property)
