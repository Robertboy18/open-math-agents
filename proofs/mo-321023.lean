import OMAStatements.S_mo_321023

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321023.main) := by
  intro h
  let G := Equiv.Perm (Fin 3)
  let a : G := Equiv.swap (0 : Fin 3) 1
  let b : G := Equiv.swap (1 : Fin 3) 2
  have hc : a ∈ Subgroup.center G := by
    apply And.left ((h G (Nat.card G) Nat.card_pos a).mp ?_)
    intro g
    simp only [pow_card_eq_one', and_self]
  have hab : b * a = a * b := Subgroup.mem_center_iff.mp hc b
  have he := congrArg (fun f : G => f 0) hab
  change (2 : Fin 3) = 1 at he
  exact (by decide : (2 : Fin 3) ≠ 1) he
