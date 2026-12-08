import OMAStatements.S_mo_35005

theorem OMA.solution : type_of% @OMA.S_mo_35005.main := by
  intro n x α β c F y hF hz₂ hz₁ hy
  have inv : ∀ m : ℕ, m ≤ n →
      (∑ k ∈ Finset.range (m + 1), c k * F k x) +
        y (m + 1) * F (m + 1) x + β (m + 1) * y (m + 2) * F m x =
        y 1 * F 1 x + (β 1 * y 2 + c 0) * F 0 x := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [Finset.sum_range_succ] <;> ring
    | succ m ih =>
      intro hm
      have hc : c (m + 1) = y (m + 1) - α (m + 1) * y (m + 2) -
          β (m + 2) * y (m + 3) := by
        linarith only [hy (m + 1) (by omega) hm]
      have hf : F (m + 2) x = α (m + 1) * F (m + 1) x +
          β (m + 1) * F m x := by
        simpa using hF (m + 1) (by omega)
      rw [Finset.sum_range_succ, ← ih (by omega), hc, hf]
      ring
  simpa [hz₁, hz₂] using inv n (Nat.le_refl n)
