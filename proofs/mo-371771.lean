import OMAStatements.S_mo_371771

theorem OMA.solution : type_of% @OMA.S_mo_371771.main := by
  intro k _ _ X Y E F G L M N _ hΔ
  intro Δ a b c d e f u v w z A B h
  have hn : Δ ≠ 0 := hΔ
  have hL : E * u + F * v = L := by
    change E * ((G * L - F * M) / Δ) + F * ((E * M - F * L) / Δ) = L
    field_simp [hn] <;> dsimp only [Δ] <;> ring
  have hM : E * w + F * z = M := by
    change E * ((G * M - F * N) / Δ) + F * ((E * N - F * M) / Δ) = M
    field_simp [hn] <;> dsimp only [Δ] <;> ring
  have h₀ := h 0 1
  have h₁ := h 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_three] at h₀ h₁
  change X e - Y c + (a * e + c * f + (-u) * N) -
    (c * c + e * d + (-w) * M) = 0 at h₀
  change X f - Y d + (b * e + d * f + (-v) * N) -
    (d * c + f * d + (-z) * M) = 0 at h₁
  apply congrArg (fun t : k => t / Δ)
  linear_combination E * h₀ + F * h₁ + N * hL - M * hM
