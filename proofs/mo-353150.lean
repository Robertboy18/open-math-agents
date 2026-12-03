import OMAStatements.S_mo_353150

namespace OMA.S_mo_353150

set_option maxRecDepth 100000 in
lemma t_row3 : tableaux [3] row = 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma t_row12 : tableaux [1,2] row = 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma t_row111 : tableaux [1,1,1] row = 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma t_hook3 : tableaux [3] hook = 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma t_hook12 : tableaux [1,2] hook = 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma t_hook111 : tableaux [1,1,1] hook = 2 := by decide +kernel
set_option maxRecDepth 100000 in
lemma t_col3 : tableaux [3] column = 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma t_col12 : tableaux [1,2] column = 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma t_col111 : tableaux [1,1,1] column = 1 := by decide +kernel

end OMA.S_mo_353150

open OMA.S_mo_353150 in
theorem OMA.solution : type_of% @OMA.S_mo_353150.main := by
  intro x y z
  simp only [expand, schur3, schur21, t_row3, t_row12, t_row111, t_hook3, t_hook12, t_hook111,
    t_col3, t_col12, t_col111]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring
