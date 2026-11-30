import Mathlib

/-!
# OEIS A088093: the greedy palindrome sequence with prime concatenations is infinite

Source: https://oeis.org/A088093
`a(1) = 2`, and `a(n+1)` is the smallest palindrome `≥ a(n)` such that the decimal concatenation
`a(1) a(2) ... a(n+1)` is a prime, so every partial concatenation is prime (2, 23, 233, 2333,
23333, 2333377, ..., A088094). Offset 1, terms 2, 3, 3, 3, 3, 77, 121, 353, 1771, 3333, ...
Conjectures (Amarnath Murthy, Sep 24 2003): (1) the sequence is infinite; (2) two successive
terms are not equal for `n > 5`. `main` states both, as a conjunction.

Conventions. Palindromes are taken in base 10: `(Nat.digits 10 p).reverse = Nat.digits 10 p`.
The concatenation of `m` followed by `p > 0` is `m * 10 ^ (number of decimal digits of p) + p`.
For `n ≥ 1`, `state n = (a(n), c(n))`, where `c(n)` is the concatenation of `a(1), ..., a(n)`;
`state 0` is an unused junk value. The next term is the infimum of the admissible palindromes,
with `sInf ∅ = 0` if there are none, so `state` is a total function. Part (1) says that for every
`n ≥ 1` some palindrome `p ≥ a(n)` makes the concatenation of `c(n)` and `p` prime. If the
sequence stopped after its `n`-th term, `state 1, ..., state n` would still be the true values
and this would fail at that `n`. When (1) holds, every infimum is the least admissible palindrome,
so `a` is the sequence of the entry, and (2) is stated for that `a`. Part (2) is read as
`a(n-1) ≠ a(n)` for every `n > 5`, since the last equal pair is `a(4) = a(5) = 3`. The other
reading, `a(n) ≠ a(n+1)` for `n > 5`, differs only by the pair `a(5) = 3 ≠ 77 = a(6)`. The
definition reproduces the 35 listed terms.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a088093

/-- `p` is a palindrome in base 10. -/
def IsPal (p : ℕ) : Prop := (Nat.digits 10 p).reverse = Nat.digits 10 p

/-- The decimal concatenation of `m` followed by `p` (for `p > 0`). -/
def concatNum (m p : ℕ) : ℕ := m * 10 ^ (Nat.digits 10 p).length + p

/-- `state n = (a(n), concatenation of a(1), ..., a(n))` for `n ≥ 1`. -/
noncomputable def state : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (2, 2)
  | n + 2 =>
    let s := state (n + 1)
    let p := sInf {q : ℕ | s.1 ≤ q ∧ IsPal q ∧ (concatNum s.2 q).Prime}
    (p, concatNum s.2 p)

/-- A088093: `a n` is the `n`-th term (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := (state n).1

/-- The concatenation `a(1) a(2) ... a(n)` (A088094 for `n ≥ 1`). -/
noncomputable def c (n : ℕ) : ℕ := (state n).2

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, a n ≤ p ∧ IsPal p ∧ (concatNum (c n) p).Prime) ∧
    (∀ n : ℕ, 5 < n → a (n - 1) ≠ a n) := by
  sorry

end OMA.S_oeis_a088093
