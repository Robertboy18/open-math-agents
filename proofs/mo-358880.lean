import OMAStatements.S_mo_358880

open OMA.S_mo_358880
open Filter

lemma single_hit_two {p : ℕ} (h : HitPrime 1 2 0 p) : p = 2 := by
  obtain ⟨hp, i, _, hd⟩ := h
  have hz : (p : ℤ) ∣ (2 : ℤ) ^ i := by simpa using hd
  have hn : p ∣ (2 : ℕ) ^ i := by exact_mod_cast hz
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hn)

lemma single_hit_bound (x : ℕ) : hitCount 1 2 0 x ≤ 1 := by
  classical
  unfold hitCount
  calc
    _ ≤ ({2} : Finset ℕ).card := by
      apply Finset.card_le_card
      intro p hp
      exact Finset.mem_singleton.mpr (single_hit_two (Finset.mem_filter.mp hp).2)
    _ = 1 := by simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358880.main) := by
  intro h
  obtain ⟨c, hc, hd⟩ := h 1 2 0 (by decide) (by decide)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / c)
  have he : ∀ᶠ x : ℕ in atTop, n ≤ Nat.primeCounting x :=
    tendsto_atTop.1 Nat.tendsto_primeCounting n
  have he' : ∀ᶠ x : ℕ in atTop, n ≤ primeCount x := by
    simpa only [primeCount, Nat.primeCounting, Nat.primeCounting',
      Nat.count_eq_card_filter_range] using he
  obtain ⟨x, hx, hnx⟩ := (hd.and he').exists
  have hnx' : (n : ℝ) ≤ (primeCount x : ℝ) := by exact_mod_cast hnx
  have habs : (1 : ℝ) < 1 := calc
    1 < (n : ℝ) * c := (div_lt_iff₀ hc).mp hn
    _ ≤ (primeCount x : ℝ) * c := mul_le_mul_of_nonneg_right hnx' hc.le
    _ = c * (primeCount x : ℝ) := mul_comm _ _
    _ ≤ (hitCount 1 2 0 x : ℝ) := hx
    _ ≤ 1 := by exact_mod_cast single_hit_bound x
  exact (lt_irrefl _) habs
