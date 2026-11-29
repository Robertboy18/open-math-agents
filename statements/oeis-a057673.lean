import Mathlib

/-!
# OEIS A057673: the smallest prime `p` with `|2^n - p|` prime is below `2^n`

Source: https://oeis.org/A057673
`a(n)` is the smallest prime `p` such that `|2^n - p|` is a prime, offset 0, terms
3, 5, 2, 3, 3, 3, 3, 19, 5, 3, 3, 19, 3, 13, ...
The entry notes (M. F. Hasler, Jan 13 2011) that the absolute value is relevant only for the
first two terms, `2^0 - a(0) = 1 - 3 = -2` and `2^1 - a(1) = 2 - 5 = -3`, and that Goldbach's
conjecture (every even number `> 2` is the sum of two primes) implies that for all further terms,
`a(n) < 2^n`. The conjecture stated here is that conclusion: for every `n ≥ 2`, `a(n) < 2^n`.
It says that every power of two `2^n ≥ 4` is the sum of two primes, so it is the binary Goldbach
conjecture restricted to powers of two (a special case of `goldbach` in formal-conjectures,
`Wikipedia/GoldbachConjecture.lean`), and it is open.

Conventions. `a n` is the infimum of the set `S n` of primes `p` with `|2^n - p|` prime, the
absolute value being computed in `ℤ`. That `S n` is nonempty, so that `a(n)` is defined at all,
is not known in general, so it is stated as part of the conjecture; together, "`S n` is nonempty
and `a n < 2^n`" says exactly that some prime `p < 2^n` has `2^n - p` prime. The definition
reproduces the 73 listed terms (checked by a separate computation), and those terms satisfy the
bound for `2 ≤ n ≤ 72`.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a057673

/-- The primes `p` such that `|2^n - p|` is prime. -/
def S (n : ℕ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ (((2 : ℤ) ^ n - p).natAbs).Prime}

/-- A057673: the smallest prime `p` such that `|2^n - p|` is prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf (S n)

theorem main : ∀ n : ℕ, 2 ≤ n → (S n).Nonempty ∧ a n < 2 ^ n := by
  sorry

end OMA.S_oeis_a057673
