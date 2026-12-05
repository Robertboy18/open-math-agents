import OMAStatements.S_mo_191071

theorem OMA.solution : type_of% @OMA.S_mo_191071.main := by
  intro h
  obtain ⟨S, hne, hcl, hcard⟩ :=
    h ℕ Unit (fun _ => 1) (fun _ x => x 0 - 1) Cardinal.mk_nat
  have hinf : S.Infinite := by
    rw [← Set.infinite_coe_iff, Cardinal.infinite_iff, hcard]
  have hpred : ∀ n, n + 1 ∈ S → n ∈ S := by
    intro n hn
    have := hcl () (fun _ => n + 1) (fun _ => hn)
    simpa using this
  have hdown : ∀ m n, m + n ∈ S → n ∈ S := by
    intro m
    induction m with
    | zero => intro n hn; simpa using hn
    | succ k ih =>
      intro n hn
      apply ih
      apply hpred
      have : k + 1 + n = k + n + 1 := by omega
      rw [← this]; exact hn
  apply hne
  ext n
  simp only [Set.mem_univ, iff_true]
  obtain ⟨m, hm, hlt⟩ := hinf.exists_gt n
  have : m = (m - n) + n := by omega
  rw [this] at hm
  exact hdown _ _ hm
