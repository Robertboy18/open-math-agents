import OMAStatements.S_arxiv_1905_12123

open MeasureTheory in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_12123.main := by
  intro Ω _ μ _ a ha ha' m hm hpair
  rw [ae_all_iff]
  intro x
  have h0 : (∫⁻ ω, OMA.S_arxiv_1905_12123.jointCount m x x ω ∂μ) = 0 := by
    rw [hpair x x]
    simp [OMA.S_arxiv_1905_12123.sineKernel, Matrix.det_fin_two]
  have hmeas : Measurable (fun ω => OMA.S_arxiv_1905_12123.jointCount m x x ω) := by
    unfold OMA.S_arxiv_1905_12123.jointCount
    simp only [if_true]
    exact (measurable_from_nat (f := fun n : ℕ => ((n * (n - 1) : ℕ) : ℝ≥0∞))).comp (hm x)
  rw [lintegral_eq_zero_iff hmeas] at h0
  filter_upwards [h0] with ω hω
  have h2 : m ω x * (m ω x - 1) = 0 := by
    have h3 := hω
    simp only [OMA.S_arxiv_1905_12123.jointCount, if_true, Pi.zero_apply] at h3
    exact_mod_cast h3
  rcases Nat.mul_eq_zero.mp h2 with h | h <;> omega
