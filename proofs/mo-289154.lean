import OMAStatements.S_mo_289154

open OMA.S_mo_289154

theorem OMA.solution : type_of% @OMA.S_mo_289154.main := by
  intro 𝕜 _ E _ _ _ _ _ _ _ _ _
  constructor
  · intro h F _ _ f hf
    have heq : {p : E × F | f p.1 = p.2} =
        ⋂ g : StrongDual 𝕜 F, {p : E × F | g (f p.1) = g p.2} := by
      ext p
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)
    rw [heq]
    apply isClosed_iInter
    intro g
    have hb : PreservesBounds (g.toLinearMap.comp f) := by
      intro s hs
      change Bornology.IsVonNBounded 𝕜 ((fun x => g (f x)) '' s)
      rw [← Set.image_image]
      exact (hf s hs).image g
    exact isClosed_eq ((h (g.toLinearMap.comp f) hb).comp continuous_fst)
      (g.continuous.comp continuous_snd)
  · intro h f hf
    apply f.continuous_of_isClosed_ker
    exact (h 𝕜 f hf).preimage
      (show Continuous (fun x : E => (x, (0 : 𝕜))) from continuous_id.prodMk continuous_const)
