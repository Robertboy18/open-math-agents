import Mathlib

/-!
# OEIS A107655: the least `m > 1` with `φ(m) = d(m)^n` has at most 12 divisors

Source: https://oeis.org/A107655
`a(n)` (offset 1) is the smallest number `m` greater than 1 such that `φ(m) = d(m)^n`, where
`d(m) = A000005(m)` is the number of positive divisors of `m`; if there is no such `m`,
`a(n) = 1`. Terms 3, 5, 85, 17, 1285, 4369, 559876, 257, 327685, 1114129, ...
Conjecture (Max Alekseyev, May 07 2010): `A000005(a(n)) ≤ 12` for all `n`.

Conventions. `φ` is `Nat.totient` and `d(m)` is `(Nat.divisors m).card`. `a n` is the least
`m > 1` with `φ(m) = d(m)^n` when one exists (`Nat.find`) and `1` otherwise, exactly as in the
entry; in the second case `d(1) = 1 ≤ 12`, so the conjecture only has content when a solution
exists. `main` quantifies over the offset range `n ≥ 1`. This definition reproduces the terms
`a(1), ..., a(10)` listed above, whose divisor counts are 2, 2, 4, 2, 4, 4, 6, 2, 4, 4.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a107655

/-- `a n` is the smallest `m > 1` with `φ(m) = d(m)^n`, or `1` if there is no such `m`. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, 1 < m ∧ m.totient = m.divisors.card ^ n then Nat.find h else 1

theorem main : ∀ n : ℕ, 1 ≤ n → (a n).divisors.card ≤ 12 := by
  sorry

end OMA.S_oeis_a107655
