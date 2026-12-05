import OMAStatements.S_mo_307079

lemma OMA.mo307079_cc : OMA.S_mo_307079.correction * OMA.S_mo_307079.conjugation = 1 := by
  unfold OMA.S_mo_307079.correction OMA.S_mo_307079.conjugation
  ext i
  fin_cases i <;> rfl

lemma OMA.mo307079_star (g : Bool) (r : OMA.S_mo_307079.AbsoluteRoot) :
    OMA.S_mo_307079.star g r = r := by
  cases g <;> simp [OMA.S_mo_307079.star, OMA.mo307079_cc]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307079.main) := by
  intro h
  have hr : OMA.S_mo_307079.restrictRoot ⟨((0 : Fin 4), (2 : Fin 4)), by decide⟩ = 2 := by
    decide
  have hs : OMA.S_mo_307079.restrictRoot ⟨((0 : Fin 4), (3 : Fin 4)), by decide⟩ = 2 := by
    decide
  obtain ⟨g, hg⟩ := h 2 (by decide) ⟨_, hr⟩ _ _ hr hs
  rw [OMA.mo307079_star] at hg
  have := congrArg (fun x => x.val.2) hg
  simp at this
