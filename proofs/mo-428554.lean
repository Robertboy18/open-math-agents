import OMAStatements.S_mo_428554

open MeasureTheory intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_428554.main := by
  intro n
  calc
    (∫ x in (0 : ℝ)..1, (1 - x ^ n) / (1 - x)) =
        ∫ x in (0 : ℝ)..1, ∑ i ∈ Finset.range n, x ^ i := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne (1 : ℝ)] with x hx
      intro _
      exact (div_eq_iff (sub_ne_zero.mpr hx.symm)).2 (geom_sum_mul_neg x n).symm
    _ = ∑ i ∈ Finset.range n, ∫ x in (0 : ℝ)..1, x ^ i := by
      exact intervalIntegral.integral_finsetSum
        (f := fun (i : ℕ) (x : ℝ) => x ^ i)
        (fun i _ => (continuous_id.pow i).intervalIntegrable _ _)
    _ = ∑ i ∈ Finset.range n, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_pow]
      simp
    _ = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k : ℕ => (1 : ℝ) / k) 0 n 1]
      simp [Finset.Ico_add_one_right_eq_Icc]
