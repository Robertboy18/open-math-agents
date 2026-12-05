import OMAStatements.S_mo_65280

lemma OMA.mo65280_int (j : ℤ) (h : j * 3 = 0) : j = 0 := by omega

lemma OMA.mo65280_key (g : DihedralGroup 0) (hg : g ^ 3 = 1) : g = 1 := by
  cases g with
  | r i =>
    rw [DihedralGroup.r_pow, DihedralGroup.one_def] at hg
    have h : i * ((3 : ℕ) : ZMod 0) = 0 := DihedralGroup.r.inj hg
    have h0 : i = 0 := OMA.mo65280_int i h
    rw [h0, DihedralGroup.one_def]
  | sr i =>
    exfalso
    have h2 : DihedralGroup.sr i * DihedralGroup.sr i = 1 := DihedralGroup.sr_mul_self i
    rw [pow_succ, pow_two, h2, one_mul, DihedralGroup.one_def] at hg
    cases hg

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65280.main) := by
  rintro ⟨π, -, -, s, hs⟩
  have hc3 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2) ^ 3 = 1 := by decide
  have hc : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2) ≠ 1 := by decide
  have h3 : (s (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2)) ^ 3 = 1 := by
    rw [← map_pow, hc3, map_one]
  have h1 := OMA.mo65280_key _ h3
  have h := congrArg (fun f => f (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2)) hs
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at h
  rw [h1, map_one] at h
  exact hc h.symm
