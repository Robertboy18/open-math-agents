import Mathlib

/-!
# OEIS A107861: Wilson's squarefree-kernel formula for subset sums of the roots of unity

Source: https://oeis.org/A107861
`a(n)` (offset 1) is the number of distinct values taken by the sums of all subsets of the
`n`-th roots of unity (the empty subset has sum 0). Terms 2, 3, 7, 9, 31, 19, 127, 81, 343, 211,
2047, 361, ...
Conjecture (T. D. Noe, May 25 2005): "It appears that David W. Wilson's conjectured formula for
A103314 may apply to this sequence also." That formula (A103314, David W. Wilson, May 08 2005) is
`a(n) = a(s(n))^(n/s(n))`, where `s(n) = A007947(n)` is the squarefree kernel of `n`. The comment
illustrates it with `a(6) = 19`, `a(12) = 19^2`, `a(18) = 19^3`, `a(10) = 211`, `a(20) = 211^2`
and `a(2^k) = 3^(2^(k-1))`.

Conventions. The `n`-th roots of unity are `Polynomial.nthRootsFinset n (1 : ℂ)`, the `n`
distinct complex roots of `X^n - 1`. `a n` is the number of complex numbers `∑ x ∈ S, x` with `S`
a subset of that set (`Set.ncard` of a finite set). `s(n)` is Mathlib's
`UniqueFactorizationMonoid.radical n`, the product of the distinct primes dividing `n`
(`s(1) = 1`), and `n / s(n)` is exact division. `main` states the formula for every `n ≥ 1`.
Counting the subset sums in `ℤ[x]/(Φ_n)` (which embeds in `ℂ` via `x ↦ exp(2πi/n)`) reproduces the
terms `a(1), ..., a(24)`, and the formula holds on all 32 listed terms. Note: the entry records no
proof, but the formula appears to follow from `[ℚ(ζ_{pm}) : ℚ(ζ_m)] = p` for primes `p ∣ m`: then
`1, ζ_{pm}, ..., ζ_{pm}^(p-1)` is a basis over `ℚ(ζ_m)`, which gives `a(pm) = a(m)^p`.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a107861

/-- The number of distinct sums `∑ x ∈ S, x` over subsets `S` of the `n`-th roots of unity. -/
noncomputable def a (n : ℕ) : ℕ :=
  {z : ℂ | ∃ S ⊆ Polynomial.nthRootsFinset n (1 : ℂ), ∑ x ∈ S, x = z}.ncard

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      a n = a (UniqueFactorizationMonoid.radical n) ^
        (n / UniqueFactorizationMonoid.radical n) := by
  sorry

end OMA.S_oeis_a107861
