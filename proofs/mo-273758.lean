import OMAStatements.S_mo_273758

open OMA.S_mo_273758

theorem OMA.solution : type_of% @OMA.S_mo_273758.main := by
  intro A H _ _ _ _ π
  constructor
  · rintro ⟨ξ, hξ, hu⟩
    obtain ⟨hd, hs⟩ := hξ
    have hn : CyclicSeparating π.toAlgHom (-ξ) := by
      constructor
      · apply Dense.mono _ hd
        rintro _ ⟨a, rfl⟩
        exact ⟨-a, by simp⟩
      · intro a ha
        apply hs a
        simpa using ha
    have he : -ξ = ξ := hu _ hn
    have ht : (2 : ℂ) • ξ = 0 := calc
      (2 : ℂ) • ξ = ξ + ξ := two_smul _ _
      _ = -ξ + ξ := congrArg (fun t => t + ξ) he.symm
      _ = 0 := neg_add_cancel _
    have hz : ξ = 0 := (smul_eq_zero.mp ht).resolve_left (by norm_num)
    subst ξ
    have hA (a : A) : a = 0 := hs a (by simp)
    have hH (x : H) : x = 0 := by
      have hx := hd x
      simpa [Set.range_const] using hx
    exact ⟨⟨fun a b => (hA a).trans (hA b).symm⟩,
      ⟨fun x y => (hH x).trans (hH y).symm⟩⟩
  · rintro ⟨hA, hH⟩
    refine ⟨0, ⟨?_, fun a _ => hA.elim a 0⟩, fun x _ => hH.elim x 0⟩
    intro x
    exact subset_closure ⟨0, hH.elim _ x⟩
