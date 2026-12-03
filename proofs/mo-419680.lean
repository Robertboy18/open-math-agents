import OMAStatements.S_mo_419680

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_419680.main := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide
