import Mathlib

/-!
# OEIS A072768: iterating RASTxx from A072643 converges to its fixed point A071673

Source: https://oeis.org/A072768
A072768 is the RASTxx transformation of A072643 (offset 1, terms 1, 2, 2, 3, 3, 3, 3, 4, 4, 3, ...;
the term `a(0) = 0` is not listed). The RASTxx transformation of `b` is the sequence that starts
with `0` and continues with the table `T(x, y) = b(x) + b(y) + 1` read by antidiagonals:
`RASTxx(b)(n) = 1 + b(A025581(n-1)) + b(A002262(n-1))` for `n ≥ 1`, as in the entry's Scheme
program. A072643(n), offset 0, is half the binary width of A014486(n), and A014486 lists, in
increasing order, the totally balanced numbers: their binary expansion has `k` 0's and `k` 1's and,
read from the most significant bit, never has more 0's than 1's so far (A014486(0) = 0). A071673
is defined by `a(0) = 0` and the table `T(x, y) = a(x) + a(y) + 1` read by antidiagonals, the
fixed point of RASTxx. Conjecture (Antti Karttunen, Jun 12 2002): A072768 first differs from
A071673 at `n = 37` and RASTxx(A072768) first differs from it at `n = 704`, "which leads to
conjecture that the repeated applications of RASTxx starting from A072643 converge towards
A071673, the fixed point of RASTxx transformation".

Conventions. Sequences are functions `ℕ → ℕ` from index `0`, and `rastxx b` is RASTxx(b), with
`rastxx b 0 = 0`; A072768 is `rastxx A072643`. Writing `m = t(t+1)/2 + j` with `0 ≤ j ≤ t`,
`A025581(m) = t - j` and `A002262(m) = j` (row `t`, column `j` of the triangles read by rows), with
`t = ⌊(√(8m+1) - 1)/2⌋` computed by `Nat.sqrt`; since `T` is symmetric, the direction in which the
antidiagonals are read does not matter. The binary expansion of `m` is `Nat.digits 2 m` reversed
(most significant bit first, empty for `0`), and the binary width is `Nat.size`. A071673 enters as
a fixed point `A` of `rastxx` (its definition says exactly `rastxx A = A`, and there is exactly one
such `A`). "Converge" is read pointwise (the product topology on `ℕ → ℕ`, `ℕ` discrete): for every
`N`, from some iteration on all iterates agree with `A` at every index `n < N`. This matches the
entry's data: the first difference moves from `37` to `704`. The definitions reproduce the listed
terms of A014486, A072643, A072768, A071673, A025581 and A002262, and the first differences at `37`
and `704`; with A072643 computed by the entry's Sage program, the third iterate agrees with A071673
at every `n < 5000`. Remark: `rastxx b n` depends
only on `b` below `n` (`A025581(n-1)`, `A002262(n-1) ≤ n - 1`), so by induction on `k` the `k`-th
iterate agrees with `A` below `k`, from any start; the statement therefore has an elementary
proof, which the entry does not record.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a072768

/-- The row `t` of `m` in the triangle read by rows: the largest `t` with `t(t+1)/2 ≤ m`. -/
def triRow (m : ℕ) : ℕ := (Nat.sqrt (8 * m + 1) - 1) / 2

/-- A002262: `T(t, j) = j`, the triangle read by rows, at position `m = t(t+1)/2 + j`. -/
def A002262 (m : ℕ) : ℕ := m - triRow m * (triRow m + 1) / 2

/-- A025581: `T(t, j) = t - j`, the triangle read by rows, at position `m = t(t+1)/2 + j`. -/
def A025581 (m : ℕ) : ℕ := triRow m - A002262 m

/-- The RASTxx transformation: `0`, then the table `T(x, y) = b(x) + b(y) + 1` read by
antidiagonals. -/
def rastxx (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + b (A025581 n) + b (A002262 n)

/-- The binary digits of `m`, most significant first (empty for `m = 0`). -/
def bits (m : ℕ) : List ℕ := (Nat.digits 2 m).reverse

/-- `m` is totally balanced: its binary expansion has as many 0's as 1's, and no prefix of it
(read from the most significant bit) has more 0's than 1's. -/
def IsTotallyBalanced (m : ℕ) : Prop :=
  (∀ k ≤ (bits m).length, ((bits m).take k).count 0 ≤ ((bits m).take k).count 1) ∧
    (bits m).count 0 = (bits m).count 1

/-- A014486: the totally balanced numbers in increasing order, offset 0. -/
noncomputable def A014486 (n : ℕ) : ℕ := Nat.nth IsTotallyBalanced n

/-- A072643: half the binary width of `A014486(n)`. -/
noncomputable def A072643 (n : ℕ) : ℕ := Nat.size (A014486 n) / 2

theorem main :
    ∀ A : ℕ → ℕ, rastxx A = A →
      ∀ N : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ n : ℕ, n < N → (rastxx^[k] A072643) n = A n := by
  sorry

end OMA.S_oeis_a072768
