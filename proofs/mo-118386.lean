import OMAStatements.S_mo_118386

open OMA.S_mo_118386

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_118386.main := by
  refine ⟨?_, ?_, ⟨3738971, ?_, ?_⟩, ⟨2561821, ?_, ?_⟩⟩
  · simp only [S, Nat.choose_eq_descFactorial_div_factorial]
    decide
  · norm_num
  · norm_num
  · simp only [S, Nat.choose_eq_descFactorial_div_factorial]
    decide
  · norm_num
  · simp only [S, Nat.choose_eq_descFactorial_div_factorial]
    decide
