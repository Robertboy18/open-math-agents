import OMAStatements.S_mo_317257

open OMA.S_mo_317257

lemma OMA.S_mo_317257.hL : L = !![0,0;1,0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma OMA.S_mo_317257.hΛ : Λ = !![0,-1;0,0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma OMA.S_mo_317257.hH : H = !![1,0;0,-1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_317257.main := by
  rw [OMA.S_mo_317257.hL, OMA.S_mo_317257.hΛ, OMA.S_mo_317257.hH]
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp <;> norm_num
