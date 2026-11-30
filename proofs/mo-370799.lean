import OMAStatements.S_mo_370799

open Cardinal

universe u

theorem OMA.S_mo_370799.noGap (κ : Cardinal.{u}) (h : ℵ₀ < κ) :
    ¬ OMA.S_mo_370799.HasGap κ := by
  rintro ⟨lower, upper, -, hu, -, -⟩
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder h.le
  have hcard : Cardinal.mk κ.ord.ToType = κ := Cardinal.mk_ord_toType κ
  have hne : Nonempty κ.ord.ToType := by
    rw [← Cardinal.mk_ne_zero_iff, hcard]
    exact (lt_of_le_of_lt zero_le h).ne'
  obtain ⟨i0⟩ := hne
  let s : ℕ → κ.ord.ToType := fun n => Nat.rec i0 (fun _ i => (exists_gt i).choose) n
  have hs : ∀ n, s n < s (n + 1) := fun n => (exists_gt (s n)).choose_spec
  have hU : (⋃ n, {x | ¬ upper (s (n + 1)) x < upper (s n) x}).Countable :=
    Set.countable_iUnion fun n => hu _ _ (hs n)
  have hex : ∃ x, x ∉ ⋃ n, {x | ¬ upper (s (n + 1)) x < upper (s n) x} := by
    by_contra hall
    have hall : ∀ x, x ∈ ⋃ n, {x | ¬ upper (s (n + 1)) x < upper (s n) x} :=
      fun x => by_contra fun hx => hall ⟨x, hx⟩
    have huniv : (Set.univ : Set κ.ord.ToType).Countable :=
      hU.mono fun x _ => hall x
    rw [Set.countable_univ_iff, ← Cardinal.mk_le_aleph0_iff, hcard] at huniv
    exact absurd h (not_lt.mpr huniv)
  obtain ⟨x, hx⟩ := hex
  have hdec : ∀ n, upper (s (n + 1)) x < upper (s n) x := by
    intro n
    by_contra hn
    exact hx (Set.mem_iUnion.mpr ⟨n, hn⟩)
  have hind : ∀ n, upper (s n) x + n ≤ upper (s 0) x := by
    intro n
    induction n with
    | zero => exact le_refl _
    | succ n ih => have := hdec n; omega
  have := hind (upper (s 0) x + 1)
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370799.main) := by
  intro hmain
  rcases hmain with h | h
  · exact OMA.S_mo_370799.noGap _ Cardinal.aleph0_lt_aleph_one h
  · exact OMA.S_mo_370799.noGap _ Cardinal.aleph0_lt_continuum h
