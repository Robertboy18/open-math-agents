import OMAStatements.S_mo_314439

theorem OMA.solution : type_of% @OMA.S_mo_314439.main := by
  intro X d d' A B r p hA hB h
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hx' : d p x < r / B := hx
    have h1 : d p x * B < r := (lt_div_iff₀ hB).1 hx'
    have h2 := (h p x).2
    show d' p x < r
    nlinarith
  · have hx' : d' p x < r := hx
    have h2 := (h p x).1
    show d p x < r / A
    rw [lt_div_iff₀ hA]
    nlinarith
