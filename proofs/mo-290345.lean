import OMAStatements.S_mo_290345

open OMA.S_mo_290345

theorem OMA.solution : type_of% @OMA.S_mo_290345.main := by
  intro n hn
  let i : Fin n := ⟨0, hn⟩
  refine ⟨fun z => z i, ?_, ?_, ?_⟩
  · fun_prop
  · exact ⟨(fun _ => 0), (fun _ => 1), zero_ne_one⟩
  · intro r hr
    ext z
    constructor
    · intro h
      exact h.1
    · intro hz
      refine ⟨hz, ?_⟩
      intro w hw
      exact (hw i).trans_eq (hz i).symm
