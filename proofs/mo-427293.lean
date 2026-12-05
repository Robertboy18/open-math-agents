import OMAStatements.S_mo_427293

theorem OMA.solution : type_of% @OMA.S_mo_427293.main := by
  refine ⟨ℤ, inferInstance,
    { tensor := fun a b => a + b
      unit := 0
      internalHom := fun b c => c - b
      dualizing := 1
      tensor_assoc := fun a b c => by omega
      tensor_comm := fun a b => by omega
      unit_tensor := fun a => by omega
      tensor_mono := fun {a b c d} h1 h2 => by omega
      closed := fun a b c => by constructor <;> intro h <;> omega
      double_dual := fun a => by omega }, ?_, 0, 0, ?_⟩
  · show (1 : ℤ) - 0 ≠ 0
    omega
  · show (1 : ℤ) - (0 + 0) ≠ (1 - 0) + (1 - 0)
    omega
