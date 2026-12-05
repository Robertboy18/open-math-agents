import OMAStatements.S_mo_106206

open OMA.S_mo_106206

theorem OMA.solution : type_of% @OMA.S_mo_106206.main := by
  intro k hk B inst S
  have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have kinds : ∀ b, S.kind b = .I 0 ∨ S.kind b = .II := by
    intro b
    by_contra! h
    obtain ⟨c, hp, hs⟩ := S.component b h.1 h.2
    have hc₁ : c.1 ≠ 0 := by
      intro hz
      simp [intersection, hz] at hs
    have hc₂ : c.2 ≠ 0 := by
      intro hz
      simp [intersection, hz] at hs
    have hi := S.isotropic
    unfold intersection at hi hp
    have hi' := (mul_eq_zero.mp hi).resolve_left hk'
    have hp' := (mul_eq_zero.mp hp).resolve_left hk'
    have hz : S.fiber.1 * S.fiber.2 = 0 := by nlinarith only [hi']
    rcases mul_eq_zero.mp hz with h₁ | h₂
    · have h₂ : S.fiber.2 = 0 := by simpa [h₁, mul_eq_zero, hc₁] using hp'
      exact S.nonzero (Prod.ext h₁ h₂)
    · have h₁ : S.fiber.1 = 0 := by simpa [h₂, mul_eq_zero, hc₂] using hp'
      exact S.nonzero (Prod.ext h₁ h₂)
  refine ⟨kinds, ?_⟩
  calc
    _ = ∑ b : B, ((if S.kind b = .I 0 then 1 else 0) +
          2 * (if S.kind b = .II then 1 else 0) : ℕ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    _ = ∑ b, (S.kind b).euler := by
      apply Finset.sum_congr rfl
      intro b hb
      rcases kinds b with h | h <;> simp [h, Kodaira.euler]
    _ = 24 := S.euler_total
