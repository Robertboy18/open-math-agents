import OMAStatements.S_mo_459324
open OMA.S_mo_459324 in
theorem OMA.solution : type_of% @OMA.S_mo_459324.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M C W commit verify hv
    refine ⟨{ P := {x : M × W × C // verify x.1 x.2.1 x.2.2 = true}
              msg := fun p => p.1.1
              dst := fun p => p.1.2.2
              honest := fun m => ⟨(m, (commit m).1, (commit m).2), hv m⟩
              correct := fun m => rfl }, fun m => rfl, fun m c => ⟨?_⟩⟩
    refine
      { toFun := fun p => ⟨p.1.1.2.1, by
          obtain ⟨⟨⟨m', w, c'⟩, h⟩, h1, h2⟩ := p
          dsimp at h1 h2
          subst h1; subst h2
          exact h⟩
        invFun := fun w => ⟨⟨(m, w.1, c), w.2⟩, rfl, rfl⟩
        left_inv := ?_
        right_inv := ?_ }
    · rintro ⟨⟨⟨m', w, c'⟩, hv'⟩, h1, h2⟩
      dsimp at h1 h2
      subst h1; subst h2
      rfl
    · rintro ⟨w, h⟩
      rfl
  · intro A B C S T
    refine ⟨{ P := {pq : S.P × T.P // S.dst pq.1 = T.msg pq.2}
              msg := fun p => S.msg p.1.1
              dst := fun p => T.dst p.1.2
              honest := fun a => ⟨(S.honest a, T.honest (S.dst (S.honest a))), (T.correct _).symm⟩
              correct := fun a => S.correct a }, fun a => rfl, fun a c => ⟨?_⟩, ?_⟩
    · refine
        { toFun := fun p => ⟨S.dst p.1.1.1, ⟨p.1.1.1, p.2.1, rfl⟩, ⟨p.1.1.2, p.1.2.symm, p.2.2⟩⟩
          invFun := fun x => ⟨⟨(x.2.1.1, x.2.2.1), x.2.1.2.2.trans x.2.2.2.1.symm⟩, x.2.1.2.1, x.2.2.2.2⟩
          left_inv := ?_
          right_inv := ?_ }
      · rintro ⟨⟨⟨p, q⟩, h⟩, h1, h2⟩
        rfl
      · rintro ⟨b, ⟨p, h1, h2⟩, ⟨q, h3, h4⟩⟩
        subst h2
        rfl
    · intro hS hT p q h
      have h' : T.msg p.1.2 = T.msg q.1.2 := hT _ _ h
      exact hS _ _ (p.2.trans (h'.trans q.2.symm))
  · intro A B C D S T
    refine ⟨{ P := S.P × T.P
              msg := fun p => (S.msg p.1, T.msg p.2)
              dst := fun p => (S.dst p.1, T.dst p.2)
              honest := fun x => (S.honest x.1, T.honest x.2)
              correct := fun x => Prod.ext (S.correct x.1) (T.correct x.2) }, fun x => rfl,
            fun x y => ⟨?_⟩, ?_⟩
    · refine
        { toFun := fun p => (⟨p.1.1, congrArg Prod.fst p.2.1, congrArg Prod.fst p.2.2⟩,
                             ⟨p.1.2, congrArg Prod.snd p.2.1, congrArg Prod.snd p.2.2⟩)
          invFun := fun q => ⟨(q.1.1, q.2.1), Prod.ext q.1.2.1 q.2.2.1, Prod.ext q.1.2.2 q.2.2.2⟩
          left_inv := ?_
          right_inv := ?_ }
      · rintro ⟨⟨p, q⟩, h1, h2⟩
        rfl
      · rintro ⟨⟨p, h1, h2⟩, ⟨q, h3, h4⟩⟩
        rfl
    · intro hS hT p q h
      have h1 : S.dst p.1 = S.dst q.1 := congrArg Prod.fst h
      have h2 : T.dst p.2 = T.dst q.2 := congrArg Prod.snd h
      exact Prod.ext (hS _ _ h1) (hT _ _ h2)
