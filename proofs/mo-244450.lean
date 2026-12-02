import OMAStatements.S_mo_244450
import Mathlib.Tactic.Simproc.Factors

theorem OMA.solution : type_of% @OMA.S_mo_244450.main := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [Nat.primeFactorsList_ofNat]
