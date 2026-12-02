import OMAStatements.S_mo_191932

open OMA.S_mo_191932

lemma mo191932_cube (a b c : ℤ) : S 3 a b c = 24 * (a * b * c) := by
  unfold S
  ring

lemma mo191932_seventh (a b c : ℤ) : S 7 a b c = -56 * (a * b * c) * Q a b c := by
  unfold S Q
  ring

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_191932.main := by
  constructor
  · intro a b c d e f
    constructor
    · unfold S
      ring
    · intro hp hq
      constructor
      · rw [mo191932_cube, mo191932_cube, hp]
      · rw [mo191932_seventh, mo191932_seventh, hp, hq]
  · intro u hu
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [S, Q]
