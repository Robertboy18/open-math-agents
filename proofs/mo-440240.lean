import OMAStatements.S_mo_440240

theorem OMA.solution : type_of% @OMA.S_mo_440240.main := by
  intro f g x f1 f2 g1 g2 hf hf2 hg hg2
  convert (hf.mul hg2).sub (hg.mul hf2) using 1 <;>
    first | rfl | (rw [hf.deriv, hg.deriv]; ring)
