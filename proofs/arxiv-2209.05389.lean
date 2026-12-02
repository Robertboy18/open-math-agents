import OMAStatements.S_arxiv_2209_05389

open OMA.S_arxiv_2209_05389

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2209_05389.main := by
  intro N s q lam A B C D hN hs _ hlo hhi _ hB _ _ hn hp
  have hNn : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNn
  have hq : 0 < q := by
    have : 0 < 4 * s / (N : ℝ) := by positivity
    linarith
  have hnum : 4 * s < (q - 2) * (N : ℝ) := by
    apply (div_lt_iff₀ hNr).mp
    linarith only [hlo]
  have hden : 0 < 2 * (N : ℝ) - (N - 2 * s) * q := sub_pos.mpr hhi
  have hk : 0 < kexp N s q := div_pos (sub_pos.mpr hnum) hden
  have hfirst : s * A = B + (q - 2) / (2 * q) * N * D := by
    linear_combination (norm := (field_simp [hq.ne'] <;> ring))
      ((N : ℝ) / 2) * hn - (1 / 2 : ℝ) * hp
  have hsecond : 2 * (1 + s) * B - 2 * s * lam * C =
      (2 * N / q - (N - 2 * s)) * D := by
    linear_combination (norm := ring) hp - ((N : ℝ) - 2 * s) * hn
  have hcoeff : (1 + kexp N s q) * (2 * (N : ℝ) - (N - 2 * s) * q) =
      2 * s * (q - 2) := by
    unfold kexp
    rw [add_mul, one_mul, div_mul_cancel₀ _ hden.ne']
    ring
  have he : Φ lam q A B C D =
      (1 + s) / (2 * s) * (1 + kexp N s q) * B -
        (1 + kexp N s q) * lam / 2 * C := by
    calc
      Φ lam q A B C D = (q - 2) / (2 * q) * D := by
        unfold Φ
        rw [hn]
        field_simp [hq.ne'] <;> ring
      _ = ((1 + kexp N s q) * (2 * (N : ℝ) - (N - 2 * s) * q)) * D /
          (4 * s * q) := by
        rw [hcoeff]
        field_simp [hq.ne', hs.ne'] <;> ring
      _ = (1 + kexp N s q) / (4 * s) * ((2 * N / q - (N - 2 * s)) * D) := by
        field_simp [hq.ne', hs.ne'] <;> ring
      _ = _ := by
        rw [← hsecond]
        field_simp [hs.ne'] <;> ring
  refine ⟨hfirst, hsecond, hk, he, ?_⟩
  rw [he]
  have hterm : 0 ≤ (1 + s) / (2 * s) * (1 + kexp N s q) * B := by positivity
  linarith only [hterm]
