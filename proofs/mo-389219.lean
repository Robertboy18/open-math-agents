import OMAStatements.S_mo_389219

noncomputable def mo389219G (p : ℂ × ℂ) : ℂ × ℂ := (p.2, 5 * (p.2 ^ 2 - p.1 - 1))

lemma mo389219_left : Function.LeftInverse mo389219G OMA.S_mo_389219.F := by
  intro p
  obtain ⟨a, b⟩ := p
  simp only [mo389219G, OMA.S_mo_389219.F, Prod.mk.injEq]
  constructor
  · trivial
  · ring

lemma mo389219_right : Function.RightInverse mo389219G OMA.S_mo_389219.F := by
  intro p
  obtain ⟨a, b⟩ := p
  simp only [mo389219G, OMA.S_mo_389219.F, Prod.mk.injEq]
  constructor
  · ring
  · trivial

lemma mo389219_bij : Function.Bijective OMA.S_mo_389219.F :=
  ⟨mo389219_left.injective, mo389219_right.surjective⟩

theorem OMA.solution : type_of% @OMA.S_mo_389219.main := by
  intro n
  exact (mo389219_bij.iterate n).existsUnique (0, 0)
