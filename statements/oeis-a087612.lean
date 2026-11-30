import Mathlib

/-!
# OEIS A087612: infinitely many primes in the Lehmer divisibility sequence

Source: https://oeis.org/A087612
`a(n)` is the square root of `A059928(n) = |det(C^n - I)|`. Here `C` is the companion matrix of
Lehmer's polynomial `x^10 + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1` and `I` is the
10 by 10 identity matrix (offset 1, terms 1, 1, 1, 3, 1, 1, 1, 3, 1, 1, 1, 9, 1, 13, 29, ...).
Conjecture (in the entry by T. D. Noe, Sep 15 2003; A059928 says the same about squares of primes,
citing Einsiedler, Everest and Ward): the sequence contains infinitely many primes.

Conventions. `C` has ones on the subdiagonal and last column `-c_0, ..., -c_9`, where `c_i` is
the coefficient of `x^i`. This is the matrix in the entry's Mathematica program, and its
characteristic polynomial is Lehmer's polynomial. The sign of the determinant does not matter
because the absolute value is taken. Since `a(n)` is the square root of `A059928(n)`,
`a(n) = p` exactly when `A059928(n) = p^2`, so the statement does not need the fact that every
term of A059928 is a square. "Contains infinitely many primes" means that infinitely many
different primes occur as values `a(n)`, `n ≥ 1`. Many primes occur more than once
(`a(4) = a(8) = 3`), and the entry counts distinct primes ("33 unique primes"). An exact
integer computation of `|det(C^n - I)|` with these coefficients gives all 72 listed terms as
perfect squares with the listed square roots.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a087612

open Polynomial

/-- Lehmer's polynomial `x^10 + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1`. -/
noncomputable def lehmer : ℤ[X] :=
  X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1

/-- The companion matrix of `lehmer`: ones on the subdiagonal, last column `-c_0, ..., -c_9`. -/
noncomputable def companion : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j => if j = 9 then -lehmer.coeff i else if i.val = j.val + 1 then 1 else 0

/-- A059928: `|det(C^n - I)|`, the number of points of period `n`. -/
noncomputable def A059928 (n : ℕ) : ℕ :=
  ((companion ^ n - 1).det).natAbs

theorem main :
    {p : ℕ | p.Prime ∧ ∃ n : ℕ, 1 ≤ n ∧ A059928 n = p ^ 2}.Infinite := by
  sorry

end OMA.S_oeis_a087612
