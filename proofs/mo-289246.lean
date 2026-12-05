import OMAStatements.S_mo_289246

def OMA.auxCast_mo_289246 {ι : Type*} {β : ι → Type*} (s : Σ i, β i) (i : ι) (h : s.1 = i) : β i :=
  cast (congrArg β h) s.2

theorem OMA.aux_mo_289246_sig {ι : Type*} {β : ι → Type*} (s : Σ i, β i) (i : ι) (h : s.1 = i) :
    (⟨i, OMA.auxCast_mo_289246 s i h⟩ : Σ i, β i) = s := by
  subst h; rfl

open OMA.S_mo_289246 in
theorem OMA.aux_mo_289246_borel (n : ℕ) : borel n = ⊥ := by
  ext w
  rw [Subgroup.mem_bot]
  constructor
  · intro h
    have h' : ∀ j x, w x ≤ j ↔ x ≤ j := h
    ext x
    exact congrArg Fin.val (le_antisymm ((h' x x).2 le_rfl) ((h' (w x) x).1 le_rfl))
  · rintro rfl; exact one_mem _

open OMA.S_mo_289246 in
theorem OMA.aux_mo_289246_range (k : ℕ) (d : Fin k → ℕ) :
    (Equiv.Perm.sigmaCongrRightHom (fun i => Fin (d i))).range
      = flagGroup (fun x : (Σ i, Fin (d i)) => x.1) := by
  ext w
  constructor
  · rintro ⟨f, rfl⟩
    intro j x
    exact Iff.rfl
  · intro hw
    have h : ∀ x, (w x).1 = x.1 := fun x =>
      le_antisymm ((hw x.1 x).2 le_rfl) ((hw (w x).1 x).1 le_rfl)
    have key : ∀ i (a : Fin (d i)),
        (⟨i, OMA.auxCast_mo_289246 (w ⟨i, a⟩) i (h ⟨i, a⟩)⟩ : Σ i, Fin (d i)) = w ⟨i, a⟩ :=
      fun i a => OMA.aux_mo_289246_sig (w ⟨i, a⟩) i (h ⟨i, a⟩)
    have bij : ∀ i, Function.Bijective (fun a : Fin (d i) => (OMA.auxCast_mo_289246 (w ⟨i, a⟩) i (h ⟨i, a⟩) : Fin (d i))) := by
      intro i
      constructor
      · intro a b hab
        have hab' : (OMA.auxCast_mo_289246 (w ⟨i, a⟩) i (h ⟨i, a⟩) : Fin (d i)) = OMA.auxCast_mo_289246 (w ⟨i, b⟩) i (h ⟨i, b⟩) := hab
        have e : w ⟨i, a⟩ = w ⟨i, b⟩ := by
          rw [← key i a, ← key i b, hab']
        have e2 := w.injective e
        simpa using e2
      · intro b
        obtain ⟨⟨i', a⟩, hx⟩ : ∃ x, w x = ⟨i, b⟩ := w.surjective _
        have hi : i = i' := by
          have := h ⟨i', a⟩
          rw [hx] at this
          exact this
        subst hi
        refine ⟨a, ?_⟩
        have e : (⟨i, OMA.auxCast_mo_289246 (w ⟨i, a⟩) i (h ⟨i, a⟩)⟩ : Σ i, Fin (d i)) = ⟨i, b⟩ := by
          rw [key i a, hx]
        simpa using e
    refine ⟨fun i => Equiv.ofBijective _ (bij i), ?_⟩
    ext1 x
    obtain ⟨i, a⟩ := x
    exact key i a

open OMA.S_mo_289246 in
theorem OMA.solution : type_of% @OMA.S_mo_289246.main := by
  refine ⟨?_, ?_⟩
  · intro k _ d _
    exact ⟨Equiv.Perm.sigmaCongrRightHom_injective, OMA.aux_mo_289246_range k d⟩
  · intro n _
    have hb := OMA.aux_mo_289246_borel n
    have hc : ∀ w, cell n w = {w} := by
      intro w
      ext g
      simp [cell, hb, Subgroup.mem_bot]
    exact ⟨hb, hc, Set.eq_univ_of_forall fun g => Set.mem_iUnion.2 ⟨g, by rw [hc]; rfl⟩⟩
