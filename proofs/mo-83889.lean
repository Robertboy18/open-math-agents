import OMAStatements.S_mo_83889

open OMA.S_mo_83889

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83889.main) := by
  intro h
  have hbad := h 0 0 (by norm_num)
  have hgood : HasSum (fun n : ℕ => L n 0 * (0 : ℝ) ^ n) (L 0 0 * (0 : ℝ) ^ (0 : ℕ)) := by
    apply hasSum_single 0
    intro n hn
    simp [zero_pow hn]
  have heq := hgood.unique hbad
  norm_num [L] at heq
