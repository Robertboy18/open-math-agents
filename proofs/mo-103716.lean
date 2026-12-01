import OMAStatements.S_mo_103716

open OMA.S_mo_103716 Filter Topology Finset

lemma necklace_exp_bound (p : ℕ) (hp : 5 ≤ p) : 4 * (p : ℝ) ≤ (2 : ℝ)^p := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (5 : ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ, Nat.cast_succ]
    linarith

lemma necklace_prime_eq (p : ℕ) (hp : p.Prime) :
    N p 2 * (p : ℝ) = (2 : ℝ)^p + ((p : ℝ) - 1) * 2 := by
  have h0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : 1 ≤ p := by have := hp.two_le; omega
  simp [N, hp.divisors, Ne.symm hp.ne_one, Nat.totient_prime hp,
    Nat.div_self hp.pos, Nat.cast_sub h1]
  <;> field_simp
  <;> ring

lemma necklace_factor_bound (p : ℕ) (hp : p.Prime) (h : 5 ≤ p) :
    N p 2 * (p : ℝ) / (2 * ((2 : ℝ)^p - 1)) ≤ 3 / 4 := by
  have hb := necklace_exp_bound p h
  have h5 : (5 : ℝ) ≤ p := by exact_mod_cast h
  have hpos : 0 < 2 * ((2 : ℝ)^p - 1) := by linarith
  rw [necklace_prime_eq p hp, div_le_iff₀ hpos]
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103716.main) := by
  intro hyp
  let R (n : ℕ) : ℝ := (∏ p ∈ Icc 1 n, N p 2) /
    ((2 : ℝ)^n / n.factorial * ∏ p ∈ Icc 1 n, ((2 : ℝ)^p - 1))
  have he (p : ℕ) : (1 - (2 : ℝ)^p) / (1 - 2) = 2^p - 1 := by ring
  have hR : Tendsto R atTop (𝓝 1) := by
    simpa only [R, Nat.cast_ofNat, he] using hyp 2 (by decide)
  have step (n : ℕ) : R (n+1) = R n *
      (N (n+1) 2 * ((n+1 : ℕ) : ℝ) / (2 * ((2 : ℝ)^(n+1) - 1))) := by
    have hn : 1 ≤ n+1 := by omega
    simp only [R, prod_Icc_succ_top hn, Nat.factorial_succ, Nat.cast_mul,
      pow_succ, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  have hlo := (tendsto_order.1 hR).1 (9/10) (by norm_num)
  have hhi := (tendsto_order.1 hR).2 (11/10) (by norm_num)
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hlo.and hhi)
  obtain ⟨p, hpk, hp⟩ := Nat.exists_infinite_primes (max (k+1) 5)
  have h5 : 5 ≤ p := by omega
  have hs : p - 1 + 1 = p := by omega
  have hstep := step (p-1)
  rw [hs] at hstep
  have hprev := hk (p-1) (by omega)
  have hnext := hk p (by omega)
  have hpos : 0 ≤ R (p-1) := by linarith [hprev.1]
  have hh := mul_le_mul_of_nonneg_left (necklace_factor_bound p hp h5) hpos
  linarith [hprev.2, hnext.1]
