import OMAStatements.S_oeis_a254835

open OMA.S_oeis_a254835

set_option maxRecDepth 4096 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a254835.main) := by
  intro h
  have h23 := h.1 23 (by decide)
  have hne : nonagons 23 ≠
      2 * nonagons 22 - 2 * nonagons 21 + 2 * nonagons 20 - nonagons 19 := by
    decide
  exact hne h23
