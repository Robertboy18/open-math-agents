import Mathlib

/-!
# OEIS A160198: the Collatz conjecture from the finiteness of a combined dropping time

Source: https://oeis.org/A160198
`a(n) = min(A122458(n), A159885(n))` for `n ≥ 1` (offset 1, terms 2, 1, 2, 1, 1, 1, 2, 1, ...).
Let `f(2n+1) = A000265(3n+2)` as in A159885, where `A000265` is the odd part, so on odd `m` the map
is `m ↦ oddpart((3m+1)/2)`, the reduced Collatz map. The entry describes `a(n)` as the least number
`k` of iterations such that either `f^k(2n+1) < 2n+1` or `A000120(f^k(2n+1)) < A000120(2n+1)`,
where `A000120` is the binary weight. Claim (Vladimir Shevelev, May 05 2009): using induction, one
can prove that the Collatz (3x+1) conjecture follows from the finiteness of `a(n)` for every `n`.

Conventions. "`a(n)` is finite" is read as the existence of an iteration count `k` meeting one of
the two conditions, as in the entry's description. This is the same as the minimum of A122458 and
A159885 being finite: A122458 (counting the 3x+1 steps of the usual iteration until a number below
`2n+1` appears) is finite exactly when some `f^k(2n+1) < 2n+1`, because each run of halvings ends
at an odd part no larger than the numbers in the run; A159885 asks for `A000120(f^k(2n+1)) ≤
A000120(n)`, and `A000120(2n+1) = A000120(n) + 1`. The value `k = 0` meets neither condition, so
`∃ k : ℕ` is the same as `∃ k ≥ 1`. "For every `n`" is the offset range `n ≥ 1`; at `n = 0` the
start `1` is fixed by `f` and no `k` exists. `f` is written on all of `ℕ` as
`m ↦ oddPart (3 * (m / 2) + 2)`, which is `A000265(3n+2)` at `m = 2n+1`, and only odd arguments
occur. The odd part is `n / 2 ^ v₂(n)` with Mathlib's `padicValNat`, and the binary weight is the
digit sum `(Nat.digits 2 n).sum`. The Collatz conjecture is the usual one, as in formal-conjectures
`Wikipedia/CollatzConjecture.lean`: under `n ↦ n / 2` (`n` even), `n ↦ 3n + 1` (`n` odd), every
positive integer reaches `1`. The claim is read as sufficiency only; the converse is immediate,
since a trajectory that reaches `1` gives `f^k(2n+1) = 1 < 2n+1`. The entry gives no proof. The
two descent conditions (smaller value, smaller weight) do not combine into one well-founded order,
so the claimed induction is not routine, and the statement is the implication as claimed. With
these definitions `a(n)` reproduces all 105 listed terms, and agrees with
`min(A122458(n), A159885(n))` for `n < 3000` (computed with the programs in the entries).

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a160198

/-- A000265: the odd part of `n`, that is, `n` with every factor `2` removed. -/
def oddPart (n : ℕ) : ℕ := n / 2 ^ padicValNat 2 n

/-- The map of A159885 and A160198: `f(2n+1) = A000265(3n+2)`, applied to `m = 2n+1`. -/
def f (m : ℕ) : ℕ := oddPart (3 * (m / 2) + 2)

/-- A000120: the binary weight (number of `1` bits) of `n`. -/
def binaryWeight (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- The usual Collatz map: halve an even number, send an odd `n` to `3n + 1`. -/
def collatzStep (n : ℕ) : ℕ := if Even n then n / 2 else 3 * n + 1

/-- If `a(n)` is finite for every `n ≥ 1`, then every positive integer reaches `1` under the
Collatz map. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ k : ℕ,
        f^[k] (2 * n + 1) < 2 * n + 1 ∨
          binaryWeight (f^[k] (2 * n + 1)) < binaryWeight (2 * n + 1)) →
      ∀ m : ℕ, 0 < m → ∃ j : ℕ, collatzStep^[j] m = 1 := by
  sorry

end OMA.S_oeis_a160198
