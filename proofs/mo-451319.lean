import OMAStatements.S_mo_451319

open OMA.S_mo_451319

theorem OMA.solution : type_of% @OMA.S_mo_451319.main := by
  intro h F exc X inst A Z hZ
  let C := closure Z
  let v : ↥Zᶜ → X := Subtype.val
  let p : ↥Cᶜ → X := Subtype.val
  let B := v ⁻¹' A
  let D := p ⁻¹' A
  let T := v ⁻¹' C
  let w : ↥Tᶜ → ↥Zᶜ := Subtype.val
  let E := w ⁻¹' B
  have hv : Continuous v := continuous_subtype_val
  have hp : Continuous p := continuous_subtype_val
  have hw : Continuous w := continuous_subtype_val
  have hC : IsClosed C := isClosed_closure
  have hT : IsClosed T := hC.preimage hv
  have hTB : T ⊆ interior B := by
    have h₁ : T ⊆ v ⁻¹' interior A := fun _ hx => hZ hx
    have h₂ : v ⁻¹' interior A ⊆ B := by
      intro x hx
      change v x ∈ A
      exact interior_subset (show v x ∈ interior A from hx)
    exact h₁.trans (interior_maximal h₂ (isOpen_interior.preimage hv))
  have hvA : Set.MapsTo v B A := fun _ hx => hx
  have hpA : Set.MapsTo p D A := fun _ hx => hx
  have hwB : Set.MapsTo w E B := fun _ hx => hx
  let mv := F.map v hv hvA
  let mp := F.map p hp hpA
  let mw := F.map w hw hwB
  have bp : Function.Bijective mp := exc X A C hC hZ
  have bw : Function.Bijective mw := exc ↥Zᶜ B T hT hTB
  let i : ↥Cᶜ → ↥Zᶜ := fun x => ⟨p x, fun hz => x.property (subset_closure hz)⟩
  let k : ↥Tᶜ → ↥Cᶜ := fun x => ⟨v (w x), x.property⟩
  have hi : Continuous i := hp.subtype_mk _
  have hk : Continuous k := (hv.comp hw).subtype_mk _
  have hiB : Set.MapsTo i D B := fun _ hx => hx
  have hkD : Set.MapsTo k E D := fun _ hx => hx
  let mi := F.map i hi hiB
  let mk' := F.map k hk hkD
  have fac₁ (a : h ↥Cᶜ D) : mv (mi a) = mp a :=
    (F.map_comp i v hi hv hiB hvA a).symm
  have fac₂ (a : h ↥Tᶜ E) : mi (mk' a) = mw a :=
    (F.map_comp k i hk hi hkD hiB a).symm
  have si : Function.Surjective mi := by
    intro b
    obtain ⟨a, ha⟩ := bw.2 b
    exact ⟨mk' a, (fac₂ a).trans ha⟩
  change Function.Bijective mv
  constructor
  · intro b d he
    obtain ⟨s, rfl⟩ := si b
    obtain ⟨t, rfl⟩ := si d
    have e : mp s = mp t := (fac₁ s).symm.trans (he.trans (fac₁ t))
    exact congrArg mi (bp.1 e)
  · intro b
    obtain ⟨a, ha⟩ := bp.2 b
    exact ⟨mi a, (fac₁ a).trans ha⟩
