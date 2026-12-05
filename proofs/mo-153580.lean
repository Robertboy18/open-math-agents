import OMAStatements.S_mo_153580

theorem OMA.solution : type_of% @OMA.S_mo_153580.main := by
  intro Q A X _ _ _ ι K γ a Y Ygen mt H hsub hgen hequiv
  refine ⟨?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      induction w using Quotient.inductionOn with
      | h u =>
        obtain ⟨x, b⟩ := u
        obtain ⟨y, hy, hyx⟩ := hw
        have h := Quotient.exact (s := OMA.S_mo_153580.uniformSetoid ι K) hyx
        obtain ⟨q, k, hk, hx, hb⟩ := h
        refine Set.mem_iUnion.2 ⟨⟨k, hk⟩, y, hy, ?_⟩
        refine Quotient.sound (s := OMA.S_mo_153580.uniformSetoid ι K) ⟨q, 1, K.one_mem, hx, ?_⟩
        change b * γ = ι q * (a * k * γ) * 1
        change b = ι q * a * k at hb
        rw [hb]; group
    · intro hz
      obtain ⟨k, y, hy, rfl⟩ := Set.mem_iUnion.1 hz
      refine ⟨Quotient.mk _ (y, a * k), ?_, rfl⟩
      refine ⟨y, hy, ?_⟩
      exact Quotient.sound (s := OMA.S_mo_153580.uniformSetoid ι K) ⟨1, k, k.2, by simp, by simp⟩
  · intro k y hy x b hxy
    have h := Quotient.exact (s := OMA.S_mo_153580.uniformSetoid ι K) hxy
    obtain ⟨q, l, hl, hx, hb⟩ := h
    change y = q • x at hx
    change a * k * γ = ι q * b * l at hb
    have hx' : x = q⁻¹ • y := by rw [hx, ← mul_smul]; simp
    refine ⟨q⁻¹, ⟨l⁻¹, K.inv_mem hl⟩, hx', ?_, ?_⟩
    · change b = ι q⁻¹ * (a * k * γ) * l⁻¹
      rw [hb, map_inv]; group
    · rw [hx', hequiv, hgen y hy]
