import OMAStatements.S_mo_401944

theorem OMA.solution : type_of% @OMA.S_mo_401944.main := by
  let f : ℝ →+ ℝ × ℝ := (AddMonoidHom.id ℝ).prod (0 : ℝ →+ ℝ)
  let g : ℝ →+ ℝ × ℝ := (AddMonoidHom.id ℝ).prod (AddMonoidHom.id ℝ)
  refine ⟨f, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ContDiff ℝ ⊤ (fun x : ℝ => (x, (0 : ℝ)))
    exact contDiff_id.prodMk contDiff_const
  · change ContDiff ℝ ⊤ (fun x : ℝ => (x, x))
    exact contDiff_id.prodMk contDiff_id
  · intro x
    rfl
  · intro x
    rfl
  · intro p
    exact Ideal.eq_bot_or_top p
  · intro x v
    exact ⟨rfl, rfl⟩
  · intro h
    have hm : ((1 : ℝ), (1 : ℝ)) ∈ Set.range g := ⟨1, rfl⟩
    rw [← h] at hm
    obtain ⟨x, hx⟩ := hm
    have hz : (0 : ℝ) = 1 := congrArg Prod.snd hx
    exact zero_ne_one hz
