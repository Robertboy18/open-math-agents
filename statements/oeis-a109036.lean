import Mathlib

/-!
# OEIS A109036: the number of irreducible partitions into smaller squares tends to infinity

Source: https://oeis.org/A109036
`a(n)` (offset 0) is the number of irreducible partitions of `n` into smaller squares, where a
partition is irreducible if no subpartition with 2 or more parts sums to a square smaller than
`n`. Terms 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 2, ...; for example `a(10) = 1`,
counting only `[9, 1]`, since `[4, 4, 1, 1]`, `[4, 1^6]` and `[1^10]` contain `[4, 4, 1]` or
`[1^4]`.
Conjecture (Franklin T. Adams-Watters, Jun 16 2005): `lim_{n→∞} a(n) = ∞`.

Conventions. A partition of `n` is a `Nat.Partition n`, a multiset of positive parts summing to
`n`. "Into smaller squares" means that every part is a square smaller than `n` (so `a(1) = 0`, and
`[n]` itself is never counted). A subpartition is a sub-multiset `t ≤ p.parts`, so each part may
be used at most as often as it occurs in `p`, and "2 or more parts" is `2 ≤ Multiset.card t`.
`a n` is the number of such partitions (`Set.ncard` of a finite set), and the limit is
`Filter.Tendsto a atTop atTop`. The definition reproduces all 102 listed terms
`a(0), ..., a(101)`.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a109036

/-- `p` is a partition of `n` into squares smaller than `n` in which no sub-multiset with at
least two parts sums to a square smaller than `n`. -/
def IsIrreducible (n : ℕ) (p : n.Partition) : Prop :=
  (∀ i ∈ p.parts, IsSquare i ∧ i < n) ∧
    ∀ t ≤ p.parts, 2 ≤ Multiset.card t → ¬ (IsSquare t.sum ∧ t.sum < n)

/-- The number of irreducible partitions of `n` into smaller squares. -/
noncomputable def a (n : ℕ) : ℕ := {p : n.Partition | IsIrreducible n p}.ncard

theorem main : Filter.Tendsto a Filter.atTop Filter.atTop := by
  sorry

end OMA.S_oeis_a109036
