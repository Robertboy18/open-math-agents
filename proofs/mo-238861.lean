import OMAStatements.S_mo_238861

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_238861.main := by
  intro f g a hf hg
  constructor
  · intro x y
    rw [← neg_sub (f x * g y) (f y * g x), ← neg_sub x y, neg_div_neg_eq]
  · have h := (hf.hasDerivAt.mul_const (g a)).sub (hg.hasDerivAt.const_mul (f a))
    have ht := hasDerivAt_iff_tendsto_slope.mp h
    convert ht using 1 <;> first | rfl | (congr 1; funext x; simp [slope, div_eq_inv_mul, smul_eq_mul] <;> ring)
