import OMAStatements.S_mo_180376
import Mathlib

open OMA.S_mo_180376

theorem OMA.solution : type_of% @OMA.S_mo_180376.main := by
  intro M₁ M₂ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    dsimp only [op]
    simp only [smul_add, ← mul_smul, add_assoc, mul_assoc, mul_left_comm, mul_comm]
  · intro a b
    simp only [op, add_comm, mul_comm]
  · rintro ⟨x, y⟩
    simp [op]
