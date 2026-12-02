import OMAStatements.S_mo_279520
import Mathlib.Tactic

open Polynomial OMA.S_mo_279520

theorem OMA.solution : type_of% @OMA.S_mo_279520.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [P₂, P₁, map_sub, derivative_add, derivative_mul, derivative_X_pow] <;> ring
  · norm_num [P₃, P₂, map_sub, derivative_add, derivative_mul, derivative_X_pow] <;> ring
  · norm_num [P₄, P₃, map_sub, derivative_add, derivative_mul, derivative_X_pow] <;> ring
  · intro h
    have e := congrArg (Polynomial.eval (0 : ℤ)) h
    norm_num [P₂, P₁, map_sub, derivative_add, derivative_mul, derivative_X_pow] at e
