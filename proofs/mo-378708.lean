import OMAStatements.S_mo_378708

theorem OMA.solution : type_of% @OMA.S_mo_378708.main := by
  intro p q r u α β s hs
  let F : ℤ × ℤ → ℤ × ℤ := fun v => (-v.1, -v.2)
  have hmem : ∀ v ∈ s, F v ∈ s := by
    intro v hv
    apply (hs (F v)).2
    change p * (-v.1) ^ 2 + q * (-v.1) * (-v.2) + r * (-v.2) ^ 2 + u = 0
    calc
      _ = p * v.1 ^ 2 + q * v.1 * v.2 + r * v.2 ^ 2 + u := by ring
      _ = 0 := (hs v).1 hv
  have hinv : ∀ v ∈ s, F (F v) = v := by
    intro ⟨x, y⟩ _
    simp [F]
  have h : (∑ v ∈ s, (α * v.1 + β * v.2)) =
      ∑ v ∈ s, -(α * v.1 + β * v.2) := by
    refine Finset.sum_nbij' F F hmem hmem hinv hinv ?_
    intro v _
    change α * v.1 + β * v.2 = -(α * (-v.1) + β * (-v.2))
    ring
  rw [Finset.sum_neg_distrib] at h
  omega
