import OMAStatements.S_arxiv_2609_19692

open OMA.S_arxiv_2609_19692

lemma tangent_of_nonzero {m n : ℕ} (hmn : m < n) {a b : ℂ}
    (hb : b ≠ 0) (he : b ^ (n - m) = a ^ n) :
    (a, b) ∈ normalizedTangents m n := by
  have hn : n ≠ 0 := by omega
  have ha : a ≠ 0 := by
    intro h
    exact (pow_ne_zero _ hb) (he.trans (by simp [h, hn]))
  refine ⟨(b / a, b), ⟨div_ne_zero hb ha, ?_⟩, ?_⟩
  · change b ^ m = (b / a) ^ n
    have hs : m + (n - m) = n := by omega
    rw [div_pow, eq_div_iff (pow_ne_zero n ha), ← he, ← pow_add, hs]
  · change (b / (b / a), b) = (a, b)
    rw [div_div_cancel₀ hb]

lemma tangent_origin {m n : ℕ} (hmn : m < n) :
    ((0 : ℂ), (0 : ℂ)) ∈ closure (normalizedTangents m n) := by
  let f : ℂ → ℂ × ℂ := fun z => (z ^ (n - m), z ^ n)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hmap : Set.MapsTo f ({0}ᶜ : Set ℂ) (normalizedTangents m n) := by
    intro z hz
    change z ≠ 0 at hz
    apply tangent_of_nonzero hmn (pow_ne_zero n hz)
    change (z ^ n) ^ (n - m) = (z ^ (n - m)) ^ n
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hz : (0 : ℂ) ∈ closure ({0}ᶜ : Set ℂ) := by
    rw [closure_compl_singleton]
    exact Set.mem_univ _
  have hn : n ≠ 0 := by omega
  have hd : n - m ≠ 0 := by omega
  simpa [f, hn, hd] using hmap.closure hf hz

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_19692.main := by
  intro m n hm hmn
  apply Set.Subset.antisymm
  · apply closure_minimal
    · rintro p ⟨⟨x,y⟩, ⟨hx, hxy⟩, rfl⟩
      change y ^ m = x ^ n at hxy
      change x ≠ 0 at hx
      change y ^ (n - m) = (y / x) ^ n
      rw [div_pow, eq_div_iff (pow_ne_zero n hx), ← hxy, ← pow_add,
        Nat.sub_add_cancel hmn.le]
    · exact isClosed_eq (continuous_snd.pow _) (continuous_fst.pow _)
  · rintro ⟨a,b⟩ he
    change b ^ (n - m) = a ^ n at he
    by_cases hb : b = 0
    · subst b
      have hd : n - m ≠ 0 := by omega
      have ha : a = 0 := by
        by_contra h
        exact (pow_ne_zero n h) (he.symm.trans (zero_pow hd))
      subst a
      exact tangent_origin hmn
    · exact subset_closure (tangent_of_nonzero hmn hb he)
