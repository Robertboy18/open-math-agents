import Mathlib

/-!
# OEIS A108399: a golden semiprime among `n^2 + k` with `0 < k < n^3`

Source: https://oeis.org/A108399
`a(n)` (offset 1) is the least positive `k` such that `n^2 + k` is a golden semiprime (A108540):
a number `p * q` with `p, q` prime and `|p φ - q| < 1`, where `φ = (1 + √5)/2`. Terms 5, 2, 6,
61, 52, 41, 28, 13, 106, 87, ...; for example `4^2 + 61 = 77 = 7 * 11` and `|7 φ - 11| < 1`.
Conjecture (Jason Earls, Jul 03 2005): for every `n > 1` there exists a number `k < n^3` such
that `n^2 + k` is a golden semiprime.

Conventions. `φ` is `Real.goldenRatio`. A golden semiprime is a number `m = p * q` for some
primes `p, q` with `|p φ - q| < 1`, as in A108540 (this forces `q > p`). `k` is a positive
integer, as in the definition of `a(n)`, so the conjecture says `a(n) < n^3` for `n > 1`.
Allowing `k = 0` would change nothing: `n^2 = p * q` forces `p = q`, and `|p φ - p| > 1` for
every prime `p`. The predicate reproduces the 36 listed terms of A108540 and the 57 listed terms
of A108399.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a108399

/-- `m` is a golden semiprime (A108540): `m = p * q` with `p, q` prime and `|p φ - q| < 1`. -/
def IsGoldenSemiprime (m : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q ∧ |(p : ℝ) * Real.goldenRatio - q| < 1

theorem main :
    ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ k < n ^ 3 ∧ IsGoldenSemiprime (n ^ 2 + k) := by
  sorry

end OMA.S_oeis_a108399
