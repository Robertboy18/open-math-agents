import OMAStatements.S_mo_379473

open CategoryTheory
open OMA.S_mo_379473

theorem OMA.solution : type_of% @OMA.S_mo_379473.main := by
  constructor
  · intro C inst x y f
    constructor
    · refine ⟨⟨x, Iso.refl x, f⟩, ?_⟩
      exact Iso.refl_trans f
    · intro p q
      constructor
      · intro h
        refine ⟨p.left.trans q.left.symm, ?_, ?_⟩
        · constructor
          · rw [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
          · rw [Iso.trans_assoc, ← h, Iso.self_symm_id_assoc]
        · intro b hb
          have hl : b.trans q.left = p.left := hb.1
          rw [← hl, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
      · rintro ⟨a, ha, _⟩
        have hl : a.trans q.left = p.left := ha.1
        have hr : a.trans q.right = p.right := ha.2
        rw [← hl, ← hr, Iso.trans_symm, Iso.trans_assoc, Iso.symm_self_id_assoc]
  · intro C D instC instD F x y p
    simp only [restrictFiber, Functor.mapIso_trans, Functor.mapIso_symm]
