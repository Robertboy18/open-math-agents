import OMAStatements.S_mo_349006

theorem OMA.solution : type_of% @OMA.S_mo_349006.main := by
  intro M Γ J A S F _ _ _ _ _ _ _ _ j sym d e h P
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq⟩
    refine ⟨fun x => (q x).comp (e x).symm.toLinearMap, fun u x => ?_⟩
    simp [hq u x]
  · rintro ⟨Q, hQ⟩
    refine ⟨fun x => (Q x).comp (e x).toLinearMap, fun u x => ?_⟩
    simp [hQ u x]
  · rintro ⟨q, hq⟩
    refine ⟨fun x => (q x).comp ((e x).symm.toLinearMap.comp (sym x)), fun u x => ?_⟩
    have h1 : sym x (d x (j u x)) = e x (j u x) := LinearMap.congr_fun (h x) (j u x)
    simp [hq u x, h1]
  · rintro ⟨T, hT⟩
    refine ⟨fun x => (T x).comp (d x), fun u x => ?_⟩
    simp [hT u x]
