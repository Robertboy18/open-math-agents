import Mathlib

/-!
# OEIS A086642: the most zeros in a column of the character table of S_n

Source: https://oeis.org/A086642
`a(n)` is the maximal number of zeros in a column of the character table of the symmetric group
`S_n` (offset 1, terms 0, 0, 1, 2, 3, 6, 9, 15, 22, 33, ...). Conjecture (Vladeta Jovovic,
Jul 28 2003): `a(n) = A000041(n) - n + 1` for `n > 2`, where `A000041(n)` is the number of
partitions of `n`. The entry records (Jovovic, Oct 17 2026) a computer verification for
`3 ≤ n ≤ 200`: every column has at least `n - 1` nonzero entries, and the column of cycle type
`(n-1, 1)` has exactly `n - 1`.

Conventions. The character table is over `ℂ`. Its rows are the irreducible characters, taken as the
set `irrChars n` of functions `S_n → ℂ` that are characters of irreducible representations
(`Representation.IsIrreducible`). Every finite-dimensional complex representation is isomorphic to
one on `Fin d → ℂ`, so it is enough to use those spaces. Non-isomorphic irreducible representations
have different characters (Mathlib's `Representation.char_orthonormal`), so each row is counted
once. The column of a permutation `g` lists the values `χ g`, and its number of zeros is the
`ncard` of `{χ ∈ irrChars n | χ g = 0}`, a finite set. Characters are class functions, so taking
the maximum over all permutations `g` gives the maximum over the columns (conjugacy classes).
`A000041(n)` is `Fintype.card (Nat.Partition n)`. It is at least `n`, so the natural-number
subtraction is exact. `IsGreatest` says that some column has this many zeros and that no column has
more. A Murnaghan-Nakayama computation of the character tables reproduces `a(1), ..., a(18)`, and
`A000041(n) - n + 1` agrees with all 32 listed terms for `3 ≤ n ≤ 34`.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a086642

/-- The irreducible complex characters of `S_n`, as functions on permutations. -/
def irrChars (n : ℕ) : Set (Equiv.Perm (Fin n) → ℂ) :=
  {χ | ∃ (d : ℕ) (ρ : Representation ℂ (Equiv.Perm (Fin n)) (Fin d → ℂ)),
    ρ.IsIrreducible ∧ ρ.character = χ}

/-- The number of zeros in the column of the character table of `S_n` at `g`. -/
noncomputable def zerosInColumn (n : ℕ) (g : Equiv.Perm (Fin n)) : ℕ :=
  {χ | χ ∈ irrChars n ∧ χ g = 0}.ncard

theorem main :
    ∀ n : ℕ, 2 < n →
      IsGreatest (Set.range (zerosInColumn n)) (Fintype.card (Nat.Partition n) - n + 1) := by
  sorry

end OMA.S_oeis_a086642
