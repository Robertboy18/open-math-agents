import OMAStatements.S_mo_288187

open OMA.S_mo_288187

lemma cusp_ratio {K : Type*} [Field K] (s : K) : s ^ 3 / s ^ 2 = s := by
  by_cases h : s = 0
  · simp [h]
  · apply (div_eq_iff (pow_ne_zero _ h)).2
    ring

lemma cusp_powers {K : Type*} [Field K] {y z : K} (h : y ^ 2 = z ^ 3) :
    (y / z) ^ 3 = y ∧ (y / z) ^ 2 = z := by
  by_cases hz : z = 0
  · have hy : y = 0 := eq_zero_of_pow_eq_zero (h.trans (by simp [hz]))
    simp [hz, hy]
  · have hs : (y / z) ^ 2 = z := by
      rw [div_pow, div_eq_iff (pow_ne_zero _ hz), h]
      ring
    refine ⟨?_, hs⟩
    rw [pow_succ, hs]
    field_simp

lemma cusp_orbit {K : Type*} [Field K] (v w : Fin 3 → K) :
    (∃ t, w = act t v) ↔ w 1 = v 1 ∧ w 2 = v 2 := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨w 0 - v 0, ?_⟩
    funext i
    fin_cases i
    · change w 0 = v 0 + (w 0 - v 0)
      ring
    · exact h₁
    · exact h₂

lemma cusp_var_poly {K : Type*} [Field K] (i : Fin 3) :
    ∃ q : Polynomial K, q.coeff 1 = 0 ∧
      ∀ u : K, q.eval u = ![0, u ^ 3, u ^ 2] i := by
  fin_cases i
  · exact ⟨0, by simp, by intro u; simp⟩
  · exact ⟨Polynomial.X ^ 3, by simp [Polynomial.coeff_X_pow], by intro u; simp⟩
  · exact ⟨Polynomial.X ^ 2, by simp [Polynomial.coeff_X_pow], by intro u; simp⟩

lemma cusp_restrict_poly {K : Type*} [Field K] (P : MvPolynomial (Fin 3) K) :
    ∃ q : Polynomial K, q.coeff 1 = 0 ∧
      ∀ u : K, q.eval u = MvPolynomial.eval ![0, u ^ 3, u ^ 2] P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    exact ⟨Polynomial.C a, by simp [Polynomial.coeff_C], by intro u; simp⟩
  | add p r hp hr =>
    obtain ⟨a, ha, ea⟩ := hp
    obtain ⟨b, hb, eb⟩ := hr
    exact ⟨a + b, by simp [ha, hb], by intro u; simp [ea, eb]⟩
  | mul_X p i hp =>
    obtain ⟨a, ha, ea⟩ := hp
    obtain ⟨b, hb, eb⟩ := cusp_var_poly (K := K) i
    exact ⟨a * b, by simp [Polynomial.mul_coeff_one, ha, hb], by intro u; simp [ea, eb]⟩

theorem OMA.solution : type_of% @OMA.S_mo_288187.main := by
  intro K _ _
  have sub : X' K ⊆ X K := by
    intro v hv
    obtain ⟨h₁, h₂⟩ := hv
    change v 1 ^ 2 = v 2 ^ 3
    rw [h₁, h₂]
    ring
  refine ⟨sub, ?_, cusp_orbit, ?_, ?_⟩
  · intro t v hv
    exact hv
  · intro v hv
    obtain ⟨h₁, h₂⟩ := cusp_powers (show v 1 ^ 2 = v 2 ^ 3 from hv)
    let w : Fin 3 → K := ![v 1 / v 2, v 1, v 2]
    refine ⟨w, ⟨⟨h₁.symm, h₂.symm⟩, (cusp_orbit v w).2 ⟨rfl, rfl⟩⟩, ?_⟩
    rintro a ⟨⟨a₁, a₂⟩, horb⟩
    obtain ⟨b₁, b₂⟩ := (cusp_orbit v a).1 horb
    funext i
    fin_cases i
    · change a 0 = v 1 / v 2
      rw [← b₁, ← b₂, a₁, a₂, cusp_ratio]
    · exact b₁
    · exact b₂
  · rintro ⟨P, hinv, hres⟩
    obtain ⟨q, hq, he⟩ := cusp_restrict_poly P
    have hX : q = Polynomial.X := by
      apply Polynomial.funext
      intro u
      let v : Fin 3 → K := ![u, u ^ 3, u ^ 2]
      have hv : v ∈ X' K := ⟨rfl, rfl⟩
      have ht : act (-u) v = ![0, u ^ 3, u ^ 2] := by simp [v, act]
      rw [Polynomial.eval_X, he, ← ht, hinv (-u) v (sub hv), hres v hv]
      rfl
    simpa [hX] using hq
