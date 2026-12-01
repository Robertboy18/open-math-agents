import OMAStatements.S_mo_417212

theorem OMA.solution : type_of% @OMA.S_mo_417212.main := by
  intro n
  constructor
  · rintro ⟨a, b, hab⟩
    by_cases hb : b = 0 <;> omega
  · intro hn
    have hd := Nat.mod_add_div n 2
    have hr := Nat.mod_lt n (by decide : 0 < 2)
    by_cases he : n % 2 = 0
    · exact ⟨n / 2, 0, by omega⟩
    · have ho : n % 2 = 1 := by omega
      have hq : 1 ≤ n / 2 := by omega
      exact ⟨n / 2 - 1, 1, by omega⟩
