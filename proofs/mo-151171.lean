import OMAStatements.S_mo_151171

open Filter OMA.S_mo_151171

lemma orderOneBound (n : ℕ) : representationCount Set.univ 1 n ≤ 2 := by
  classical
  let s (j : ℕ) : Set (Fin j → ℕ) :=
    {f | Monotone f ∧ Set.range f ⊆ Set.univ ∧ ∑ i, f i = n}
  have h₀ : s 0 ⊆ {(fun _ : Fin 0 => n)} := by
    intro f hf
    exact Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)
  have h₁ : s 1 ⊆ {(fun _ : Fin 1 => n)} := by
    intro f hf
    have hsum : ∑ i, f i = n := hf.2.2
    rw [Fin.sum_univ_one] at hsum
    apply Set.mem_singleton_iff.mpr
    funext i
    rw [Fin.eq_zero i]
    exact hsum
  have b₀ : (s 0).ncard ≤ 1 := by
    simpa only [Set.ncard_singleton] using Set.ncard_le_ncard h₀
  have b₁ : (s 1).ncard ≤ 1 := by
    simpa only [Set.ncard_singleton] using Set.ncard_le_ncard h₁
  change (∑ j ∈ Finset.range (1 + 1), (s j).ncard) ≤ 2
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  exact Nat.add_le_add b₀ b₁

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_151171.main) := by
  intro h
  have hb : IsAsymptoticAddBasis Set.univ 1 := by
    apply Eventually.of_forall
    intro n
    exact ⟨fun _ => n, fun _ => Set.mem_univ _, Fin.sum_univ_one _⟩
  obtain ⟨c, hc, hf⟩ := h Set.univ 1 hb
  have ht : Tendsto (fun n : ℕ => c * Real.log n) atTop atTop :=
    Tendsto.const_mul_atTop hc (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨n, hn, hlarge⟩ := (hf.and_eventually (ht.eventually_ge_atTop 2)).exists
  have hbound : (representationCount Set.univ 1 n : ℝ) ≤ 2 := by
    exact_mod_cast orderOneBound n
  exact (not_lt_of_ge (le_trans hbound hlarge)) hn
