import Mathlib

/-!
# OEIS A053029: which moduli give four zeros per Pisano period

Source: https://oeis.org/A053029
A053029 lists the numbers `m` with 4 zeros in the Fibonacci numbers mod `m`, that is, with
A001176(m) = 4, where A001176(m) is the number of zeros in the fundamental period of the
Fibonacci numbers mod `m`. Offset 1, terms 5, 10, 13, 17, 25, 26, 34, 37, 50, 53, 61, 65, ...
Conjecture (an unsigned comment in the entry, which was created by Henry Bottomley,
Feb 23 2000): `m` is on this list iff `m` is an odd number all of whose factors are on this list
or `m` is twice such an odd number.

Conventions. As in the merged statement `oeis-a053031` (the companion list for one zero), the
fundamental (Pisano) period `π(m)` is the least `p > 0` with `F(p) ≡ 0` and `F(p+1) ≡ 1 (mod m)`,
where `F = Nat.fib`, `F(0) = 0`, `F(1) = 1`, and the number of zeros is the number of
`k ∈ {0, ..., π(m) - 1}` with `m ∣ F(k)`. The list consists of positive integers, so `m ≥ 1`.
"Factors" is read as prime factors. "An odd number all of whose factors are on this list" is read
as an odd number greater than 1: 1 has no prime factors, so the vacuous reading would put 1 and
2 = 2·1 on the list, but the Fibonacci numbers mod 1 and mod 2 have only one zero per period, and
the list starts at 5. Within these conventions the definition reproduces the 56 listed terms and
the listed terms of A001176, and the equivalence holds for all `m ≤ 5000` (checked by a separate
computation).

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a053029

/-- `p` is a positive period of the Fibonacci numbers mod `m`, in the sense that
`F(p) ≡ 0` and `F(p+1) ≡ 1 (mod m)`. -/
def IsPisanoPeriod (m p : ℕ) : Prop :=
  0 < p ∧ Nat.fib p % m = 0 ∧ Nat.fib (p + 1) % m = 1 % m

/-- The Pisano period `π(m)` (A001175): the least such `p`. -/
noncomputable def pisanoPeriod (m : ℕ) : ℕ :=
  sInf {p : ℕ | IsPisanoPeriod m p}

/-- A001176: the number of zeros in one Pisano period of the Fibonacci numbers mod `m`. -/
noncomputable def fibZeros (m : ℕ) : ℕ :=
  ((Finset.range (pisanoPeriod m)).filter (fun k => Nat.fib k % m = 0)).card

theorem main :
    ∀ m : ℕ, 1 ≤ m →
      (fibZeros m = 4 ↔
        (Odd m ∧ 1 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → fibZeros p = 4) ∨
        (∃ k : ℕ, m = 2 * k ∧ Odd k ∧ 1 < k ∧
          ∀ p : ℕ, p.Prime → p ∣ k → fibZeros p = 4)) := by
  sorry

end OMA.S_oeis_a053029
