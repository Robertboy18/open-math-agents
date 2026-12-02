import OMAStatements.S_arxiv_2311_07740

private lemma point_in_range_of_coprime {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (P : B) (m n : ℕ) (hc : m.Coprime n)
    (hm : m • P ∈ Set.range f) (hn : n • P ∈ Set.range f) :
    P ∈ Set.range f := by
  obtain ⟨X, hX⟩ := hm
  obtain ⟨Y, hY⟩ := hn
  have hbez := Nat.gcd_eq_gcd_ab m n
  rw [show Nat.gcd m n = 1 from hc] at hbez
  refine ⟨Nat.gcdA m n • X + Nat.gcdB m n • Y, ?_⟩
  rw [map_add, map_zsmul, map_zsmul, hX, hY]
  have hm' : m • P = (m : ℤ) • P := by simp
  have hn' : n • P = (n : ℤ) • P := by simp
  rw [hm', hn', smul_smul, smul_smul, ← add_smul]
  rw [mul_comm (Nat.gcdA m n), mul_comm (Nat.gcdB m n), ← hbez]
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_07740.main := by
  intro F _ _ _ E _ n₁ n₂ h₁ h₂ P _ hQ hR
  apply point_in_range_of_coprime _ P _ _ _ hR hQ
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ h₁)
