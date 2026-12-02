import OMAStatements.S_mo_476950

theorem OMA.solution : type_of% @OMA.S_mo_476950.main := by
  intro X _ f g hf hg hfg p
  have ff (x : X) : f (f x) = f x := DFunLike.congr_fun hf x
  have gg (x : X) : g (g x) = g x := DFunLike.congr_fun hg x
  have fg (x : X) : f (g x) = g (f x) := DFunLike.congr_fun hfg x
  have pf (x : X) : p (f x) = p x := by
    change f (g (f x)) = f (g x)
    rw [← fg x, ff]
  have pg (x : X) : p (g x) = p x := by
    change f (g (g x)) = f (g x)
    rw [gg]
  refine ⟨sSupHom.ext (fun x => (pf (g x)).trans (pg x)), ?_,
    sSupHom.ext pf, sSupHom.ext pg, ?_⟩
  · apply Set.ext
    intro x
    constructor
    · rintro ⟨y, rfl⟩
      change f (f (g y)) = f (g y) ∧ g (f (g y)) = f (g y)
      refine ⟨ff (g y), ?_⟩
      rw [← fg (g y), gg]
    · rintro ⟨hx, hy⟩
      refine ⟨x, ?_⟩
      change f (g x) = x
      rw [hy, hx]
  · intro Y _ q
    constructor
    · rintro ⟨hfq, hgq⟩
      apply sSupHom.ext
      intro x
      calc
        q (f (g x)) = q (g x) := DFunLike.congr_fun hfq (g x)
        _ = q x := DFunLike.congr_fun hgq x
    · intro h
      have hq (x : X) : q (p x) = q x := DFunLike.congr_fun h x
      constructor
      · apply sSupHom.ext
        intro x
        calc
          q (f x) = q (p (f x)) := (hq (f x)).symm
          _ = q (p x) := congrArg (fun t : X => q t) (pf x)
          _ = q x := hq x
      · apply sSupHom.ext
        intro x
        calc
          q (g x) = q (p (g x)) := (hq (g x)).symm
          _ = q (p x) := congrArg (fun t : X => q t) (pg x)
          _ = q x := hq x
