import OMAStatements.S_mo_180297

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_180297.main := by
  decide +kernel
