import OMAStatements.S_mo_242374

-- General linear algebra: complements of ker d correspond to sections of a surjection d.
theorem OMA.mo242374_key {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (d : V →ₗ[R] W) (hd : Function.Surjective d)
    (P : Submodule R V) :
    IsCompl (LinearMap.ker d) P ↔
      ∃! s : W →ₗ[R] V, d.comp s = LinearMap.id ∧ LinearMap.range s = P := by
  constructor
  · intro hc
    have hinj : Function.Injective (d.domRestrict P) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hx
      have h0 : (x : V) ∈ LinearMap.ker d ⊓ P := ⟨hx, x.2⟩
      rw [hc.inf_eq_bot, Submodule.mem_bot] at h0
      simp [Subtype.ext_iff, h0]
    have hsurj : Function.Surjective (d.domRestrict P) := by
      intro w
      obtain ⟨v, rfl⟩ := hd w
      have hv : v ∈ LinearMap.ker d ⊔ P := by rw [hc.sup_eq_top]; trivial
      obtain ⟨k, hk, q, hq, rfl⟩ := Submodule.mem_sup.1 hv
      refine ⟨⟨q, hq⟩, ?_⟩
      rw [LinearMap.mem_ker] at hk
      simp [hk]
    let e := LinearEquiv.ofBijective (d.domRestrict P) ⟨hinj, hsurj⟩
    have hds : ∀ w, d (P.subtype (e.symm w)) = w := by
      intro w
      have := e.apply_symm_apply w
      exact this
    refine ⟨P.subtype ∘ₗ e.symm.toLinearMap, ⟨?_, ?_⟩, ?_⟩
    · ext w
      exact hds w
    · rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e.symm), Submodule.range_subtype]
    · rintro s' ⟨hs1, hs2⟩
      ext w
      have h1 : s' w - P.subtype (e.symm w) ∈ LinearMap.ker d ⊓ P := by
        refine Submodule.mem_inf.2 ⟨?_, ?_⟩
        · rw [LinearMap.mem_ker, map_sub, hds]
          have := LinearMap.congr_fun hs1 w
          simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
          rw [this, sub_self]
        · refine P.sub_mem ?_ (e.symm w).2
          rw [← hs2]; exact LinearMap.mem_range_self s' w
      rw [hc.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at h1
      exact h1
  · rintro ⟨s, ⟨hs1, hs2⟩, -⟩
    have hds : ∀ w, d (s w) = w := fun w => by
      have := LinearMap.congr_fun hs1 w
      simpa using this
    subst hs2
    constructor
    · rw [Submodule.disjoint_def]
      rintro x hx ⟨w, rfl⟩
      rw [LinearMap.mem_ker, hds] at hx
      simp [hx]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have : x = (x - s (d x)) + s (d x) := by abel
      rw [this]
      refine Submodule.add_mem_sup ?_ (LinearMap.mem_range_self s _)
      rw [LinearMap.mem_ker, map_sub, hds, sub_self]

theorem OMA.solution : type_of% @OMA.S_mo_242374.main := by
  intro E F _ _ _ _ _ _ H K _ _ I J G M _ _ _ _ _ _ _ _ _ p _ d hd P
  exact OMA.mo242374_key d hd P
