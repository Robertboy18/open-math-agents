import OMAStatements.S_mo_299522

open OMA.S_mo_299522

def edgeTable (a b c : Bool) : Fin 3 → Fin 3 → Bool :=
  ![![false, a, b], ![a, false, c], ![b, c, false]]

lemma edgeTable_counts (a b c : Bool) :
    (∀ i, triangles (edgeTable a b c) i = 0) ∨
    (∀ i, triangles (edgeTable a b c) i = 1) := by
  cases a <;> cases b <;> cases c <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_299522.main := by
  intro E hdiag hsym
  have he : E = edgeTable (E 0 1) (E 0 2) (E 1 2) := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact hdiag _ | exact hsym _ _
  rw [he]
  exact edgeTable_counts _ _ _
