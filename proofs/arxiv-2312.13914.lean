import OMAStatements.S_arxiv_2312_13914

namespace ConeProof

lemma primitive_coprime {x y z : ℤ} (h : x * y = z ^ 2)
    (hp : ∀ d : ℤ, d ∣ x → d ∣ y → d ∣ z → IsUnit d) : IsCoprime x y := by
  apply isCoprime_of_prime_dvd
  · rintro ⟨rfl, rfl⟩
    have hz : z = 0 := by simpa using h.symm
    subst z
    simpa using hp 0 (dvd_refl _) (dvd_refl _) (dvd_refl _)
  · intro p hpr hx hy
    have hz : p ∣ z ^ 2 := h ▸ dvd_mul_of_dvd_left hx y
    exact hpr.not_unit (hp p hx hy (hpr.dvd_of_dvd_pow hz))

lemma parametrize {x y z : ℤ} (h : x * y = z ^ 2) (hc : IsCoprime x y) :
    ∃ ε u v : ℤ, (ε = 1 ∨ ε = -1) ∧ IsCoprime u v ∧
      x = ε * u ^ 2 ∧ y = ε * v ^ 2 ∧ z = u * v := by
  obtain ⟨u, hu⟩ := Int.sq_of_isCoprime hc h
  obtain ⟨v, hv⟩ := Int.sq_of_isCoprime hc.symm ((mul_comm y x).trans h)
  have hnon : 0 ≤ x * y := by rw [h]; exact sq_nonneg z
  have hε : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ x = ε * u ^ 2 ∧ y = ε * v ^ 2 := by
    have hu0 := sq_nonneg u
    have hv0 := sq_nonneg v
    rcases Int.mul_nonneg_iff.mp hnon with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩ <;> simp only [one_mul] <;> omega
    · refine ⟨-1, Or.inr rfl, ?_, ?_⟩ <;> simp only [neg_one_mul] <;> omega
  obtain ⟨ε, he, hx, hy⟩ := hε
  have hux : u ∣ x := ⟨ε * u, by rw [hx]; ring⟩
  have hvy : v ∣ y := ⟨ε * v, by rw [hy]; ring⟩
  have huv := (hc.of_isCoprime_of_dvd_left hux).of_isCoprime_of_dvd_right hvy
  have hz : z ^ 2 = (u * v) ^ 2 := by
    rw [← h, hx, hy]
    rcases he with rfl | rfl <;> ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with hz' | hz'
  · exact ⟨ε, u, v, he, huv, hx, hy, hz'⟩
  · exact ⟨ε, -u, v, he, huv.neg_left, by simpa using hx, hy, by simpa using hz'⟩

lemma unique_pair {u v a b : ℤ} (hu : a ^ 2 = u ^ 2) (hv : b ^ 2 = v ^ 2)
    (h : u * v = a * b) : (a = u ∧ b = v) ∨ (a = -u ∧ b = -v) := by
  by_cases h0 : u = 0
  · subst u
    have ha : a = 0 := by simpa using hu
    subst a
    simpa using sq_eq_sq_iff_eq_or_eq_neg.mp hv
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with rfl | ha
  · exact Or.inl ⟨rfl, mul_left_cancel₀ h0 h.symm⟩
  · refine Or.inr ⟨ha, mul_left_cancel₀ h0 ?_⟩
    rw [ha] at h
    linear_combination h

end ConeProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_13914.main := by
  refine ⟨fun _ _ _ h hp ↦ ConeProof.parametrize h (ConeProof.primitive_coprime h hp), ?_, ?_⟩
  · intro ε u v he hc
    have hp : IsCoprime (u ^ 2) (v ^ 2) := hc.pow
    constructor
    · rcases he with rfl | rfl <;> ring
    · intro d hx hy _
      apply hp.isRelPrime
      · rcases he with rfl | rfl <;> simpa using hx
      · rcases he with rfl | rfl <;> simpa using hy
  · intro ε u v ε' a b he he' hc _ hx hy hz
    have hn : ¬ (u ^ 2 = 0 ∧ v ^ 2 = 0) := by
      rintro ⟨hu, hv⟩
      have hu' : u = 0 := by simpa using hu
      have hv' : v = 0 := by simpa using hv
      exact not_isCoprime_zero_zero (hu' ▸ hv' ▸ hc)
    have hs : ε = ε' := by
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> try rfl
      all_goals
        exfalso
        apply hn
        constructor <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg u, sq_nonneg v]
    subst ε'
    refine ⟨rfl, ConeProof.unique_pair ?_ ?_ hz⟩
    · rcases he with rfl | rfl <;> linarith
    · rcases he with rfl | rfl <;> linarith
