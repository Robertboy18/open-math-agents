import OMAStatements.S_mo_285593

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_285593.main := by
  intro C _ S I W e hW diag hdiag swap hswap X f H hH
  refine ⟨⟨fun n => I.obj (X n), fun n => swap (X n) ≫ diag (S.obj (X n)) ≫ I.map (H n)⟩,
    fun b => ⟨⟨fun n => (e b).app (X n), fun n => ?_⟩, fun n => hW b (X n)⟩⟩
  dsimp only
  have hn := (e b).naturality (H n)
  simp only [CategoryTheory.Functor.id_map] at hn
  rw [← CategoryTheory.Category.assoc, hswap, ← CategoryTheory.Category.assoc, hdiag,
    CategoryTheory.Category.assoc, ← hn, ← CategoryTheory.Category.assoc, hH]
