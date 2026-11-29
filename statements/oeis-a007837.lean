import Mathlib

/-!
# OEIS A007837: Gauss congruences for set partitions with distinct block sizes

Source: https://oeis.org/A007837
`a(n)` is the number of partitions of an `n`-set with distinct block sizes, offset 0, terms
1, 1, 1, 4, 5, 16, 82, 169, 541, 2272, ... (e.g.f. `Product_{m >= 1} (1 + x^m/m!)`).
Conjecture (Peter Bala, Mar 17 2022): the Gauss congruences
`a(n*p^k) == a(n*p^(k-1)) (mod p^k)` hold for all primes `p` and positive integers `n` and `k`.
The entry adds (Vladeta Jovovic, Sep 26 2026) that `A261599(n) = (1/n)*Sum_{d|n} mu(n/d)*a(d)` is
an integer, so `n` divides `Sum_{d|n} mu(n/d)*a(d)`, and that this proves the conjecture. So this
is a solved problem; it is stated here as the entry states it.

Conventions. The `n`-set is `Fin n`, and a partition of it is a `Finpartition` of
`Finset.univ`; its blocks are its `parts`, which are nonempty by definition. "Distinct block
sizes" means that `Finset.card` is injective on the set of blocks. The empty set has exactly one
partition (with no blocks), so `a 0 = 1`, matching the entry. The congruence is stated in `ℕ` as
`Nat.ModEq`, which for natural numbers is the same as the congruence of the integers. This
definition was checked against the listed terms for `n ≤ 9` by enumerating set partitions with a
separate program, and the congruences were checked numerically for `n * p^k < 150`.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a007837

/-- A007837: the number of partitions of `Fin n` whose blocks have pairwise distinct sizes. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {P : Finpartition (Finset.univ : Finset (Fin n)) //
    Set.InjOn Finset.card (P.parts : Set (Finset (Fin n)))}

theorem main :
    ∀ p : ℕ, p.Prime → ∀ n k : ℕ, 0 < n → 0 < k →
      a (n * p ^ k) ≡ a (n * p ^ (k - 1)) [MOD p ^ k] := by
  sorry

end OMA.S_oeis_a007837
