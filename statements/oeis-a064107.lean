import Mathlib

/-!
# OEIS A064107: the continued fraction of e^e is infinite and aperiodic

Source: https://oeis.org/A064107
A064107 lists the continued fraction quotients of `e^e = 15.15426224...` (decimal expansion
A073226), offset 0: 15, 6, 2, 13, 1, 3, 6, 2, 1, 1, 5, ... (Labos Elemer, Sep 17 2001).
Conjecture (recorded by Vladimir Reshetnikov, Apr 27 2013): "It was conjectured (but remains
unproved) that this sequence is infinite and aperiodic, but it is difficult to determine who first
posed this problem."

Conventions. `e^e` is `Real.exp (Real.exp 1)`. The continued fraction is Mathlib's regular
continued fraction `GenContFract.of x`: its integer part `.h` is the term `a(0) = 15`, and its
partial denominators `.partDens` (a possibly finite sequence, all partial numerators being `1`) are
the terms `a(1), a(2), ...`, so `a(n + 1)` is `partDens.get? n`. "Infinite": the continued fraction
does not terminate. "Aperiodic": the sequence of terms is not eventually periodic, that is, there
are no `N` and `p > 0` with the `(n + p)`-th partial denominator equal to the `n`-th for every
`n ≥ N` (this also rules out purely periodic expansions; leaving out the integer part does not
change eventual periodicity). By Lagrange's theorem the two together say that `e^e` is neither
rational nor a quadratic irrational; the statement keeps the entry's wording. This is the form of
the merged statement for e^e^e (A159825). formal-conjectures states that `e^e` is irrational
(equivalent to the first conjunct) and that it is transcendental (stronger than both); the
conjecture here lies strictly between them. The floor-and-invert algorithm of `GenContFract.of`,
run on `e^e` to 400 digits, gives the first 60 listed terms.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a064107

/-- The regular continued fraction of `e^e`. -/
noncomputable def cf : GenContFract ℝ := GenContFract.of (Real.exp (Real.exp 1))

/-- The continued fraction of `e^e` is infinite and not eventually periodic. -/
theorem main :
    ¬ cf.Terminates ∧
      ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → cf.partDens.get? (n + p) = cf.partDens.get? n := by
  sorry

end OMA.S_oeis_a064107
