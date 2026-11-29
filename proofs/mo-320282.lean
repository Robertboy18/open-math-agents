import OMAStatements.S_mo_320282

theorem OMA.mo320282_two_inv (n : ℕ) : ((n : ZMod (2*n+1)) + 1) * 2 = 1 := by
  have h : ((2*n+1 : ℕ) : ZMod (2*n+1)) = 0 := ZMod.natCast_self _
  push_cast at h
  linear_combination h

theorem OMA.solution : type_of% @OMA.S_mo_320282.main := by
  intro n
  refine ⟨fun x => x + x, fun x y => x + y, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have h2 := OMA.mo320282_two_inv n
    change a + a = b + b at hab
    calc a = ((n : ZMod (2*n+1)) + 1) * (a + a) := by linear_combination (-a) * h2
      _ = ((n : ZMod (2*n+1)) + 1) * (b + b) := by rw [hab]
      _ = b := by linear_combination b * h2
  · intro x y; exact add_comm x y
  · intro x y z hyz h; exact hyz (add_left_cancel h)
  · intro x y hxy
    refine ⟨fun h => hxy (add_left_cancel h).symm, fun h => hxy (add_right_cancel h)⟩
