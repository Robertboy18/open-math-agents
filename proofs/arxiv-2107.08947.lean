import OMAStatements.S_arxiv_2107_08947

namespace OMA.S_arxiv_2107_08947_proof

open Finset

lemma abs_le_one_add_sq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c : K) : |c| ≤ 1 + c ^ 2 := by
  nlinarith [sq_abs c, sq_nonneg (|c| - 1), abs_nonneg c]

lemma key {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q : ℕ) (a : ℕ → K) (x : K) (hqp : q ≤ p)
    (haq : a q ≠ 0) (hap : a p ≠ 0) (hx : x ≠ 0)
    (hroot : ∑ i ∈ range (p - q + 1), a (q + i) * x ^ (q + i) = 0) :
    ((p + 1 : K) * ∑ i ∈ range (p - q + 1), (a (q + i) / a q) ^ 2)⁻¹ < |x| := by
  set N := p - q with hN
  set c : ℕ → K := fun i => a (q + i) / a q with hc
  have hc0 : c 0 = 1 := by simp [hc, haq]
  have hcN : c N ≠ 0 := by
    simp only [hc, hN]
    rw [Nat.add_sub_cancel' hqp]
    exact div_ne_zero hap haq
  have hxq : a q * x ^ q ≠ 0 := mul_ne_zero haq (pow_ne_zero _ hx)
  have hsum0 : ∑ i ∈ range (N + 1), c i * x ^ i = 0 := by
    have h : ∑ i ∈ range (N + 1), a (q + i) * x ^ (q + i)
        = (a q * x ^ q) * ∑ i ∈ range (N + 1), c i * x ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [hc, pow_add]
      field_simp
    rw [h] at hroot
    rcases mul_eq_zero.mp hroot with h1 | h1
    · exact absurd h1 hxq
    · exact h1
  rw [Finset.sum_range_succ'] at hsum0
  simp only [hc0, pow_zero, mul_one] at hsum0
  have hneg : ∑ i ∈ range N, c (i + 1) * x ^ (i + 1) = -1 := by linear_combination hsum0
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hneg; simp at hneg
    · exact h
  -- the sum of squares
  have hS : ∑ i ∈ range (N + 1), c i ^ 2 = ∑ i ∈ range N, c (i + 1) ^ 2 + 1 := by
    rw [Finset.sum_range_succ', hc0]; ring
  set S' := ∑ i ∈ range N, c (i + 1) ^ 2 with hS'
  have hS'pos : 0 < S' := by
    have hmem : N - 1 ∈ range N := Finset.mem_range.mpr (by omega)
    have h1 : c (N - 1 + 1) ^ 2 ≤ S' :=
      Finset.single_le_sum (f := fun i => c (i + 1) ^ 2) (fun i _ => sq_nonneg _) hmem
    have h2 : N - 1 + 1 = N := by omega
    rw [h2] at h1
    have h3 : 0 < c N ^ 2 := by positivity
    linarith
  show ((p + 1 : K) * ∑ i ∈ range (N + 1), c i ^ 2)⁻¹ < |x|
  rw [hS]
  have hp0 : (0 : K) ≤ p := Nat.cast_nonneg p
  have hNp : (N : K) ≤ p := by exact_mod_cast Nat.sub_le p q
  have hpos : 0 < (p + 1 : K) * (S' + 1) := by positivity
  have hax : 0 < |x| := abs_pos.mpr hx
  suffices h : 1 < |x| * ((p + 1 : K) * (S' + 1)) by
    rw [inv_lt_iff_one_lt_mul₀ hpos]; linarith [mul_comm |x| ((p + 1 : K) * (S' + 1))]
  rcases le_or_gt 1 |x| with h1 | h1
  · nlinarith
  · have hb : 1 ≤ |x| * ((N : K) + S') := by
      have e1 : (1 : K) = |∑ i ∈ range N, c (i + 1) * x ^ (i + 1)| := by rw [hneg]; simp
      have e2 : |∑ i ∈ range N, c (i + 1) * x ^ (i + 1)|
          ≤ ∑ i ∈ range N, |c (i + 1)| * |x| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
        rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (abs_nonneg x) h1.le (by omega))
          (abs_nonneg _)
      have e3 : ∑ i ∈ range N, |c (i + 1)| * |x| ≤ ∑ i ∈ range N, (1 + c (i + 1) ^ 2) * |x| :=
        Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_right (abs_le_one_add_sq _) (abs_nonneg x))
      have e4 : ∑ i ∈ range N, (1 + c (i + 1) ^ 2) * |x| = |x| * ((N : K) + S') := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, hS']; simp; ring
      linarith
    nlinarith

end OMA.S_arxiv_2107_08947_proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_08947.main := by
  intro K _ _ _hord p q a x hqp haq hap hx hroot
  exact OMA.S_arxiv_2107_08947_proof.key p q a x hqp haq hap hx hroot
