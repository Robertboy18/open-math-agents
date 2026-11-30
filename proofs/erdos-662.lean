import OMAStatements.S_erdos_662
import Mathlib

lemma OMA.erdos662_card (m : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    m ≤ ((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
        (fun p => p.1 < p.2 ∧ dist (((p.1 : ℕ) : ℂ)) (((p.2 : ℕ) : ℂ)) ≤ t)).card := by
  have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
        (fun p => p.1 < p.2 ∧ dist (((p.1 : ℕ) : ℂ)) (((p.2 : ℕ) : ℂ)) ≤ t))
    (fun k : Fin m => (k.castSucc, k.succ)) ?_ ?_
  · simpa using h
  · intro k _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    refine ⟨Fin.castSucc_lt_succ, ?_⟩
    have : dist (((k.castSucc : Fin (m + 1)) : ℕ) : ℂ) (((k.succ : Fin (m + 1)) : ℕ) : ℂ) = 1 := by
      simp [Complex.dist_eq]
    rw [this]; exact ht
  · intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    exact Fin.castSucc_injective _ hab.1

theorem OMA.disproof : ¬ (type_of% @OMA.S_erdos_662.main) := by
  intro h
  obtain ⟨N, hN⟩ := h 1
  have h1 := hN (N + OMA.S_erdos_662.f 1 + 1 + 1) (by omega) (fun i => ((i : ℕ) : ℂ)) ?_
  · have h2 := OMA.erdos662_card (N + OMA.S_erdos_662.f 1 + 1) 1 le_rfl
    omega
  · intro i j hij
    rw [Complex.dist_eq]
    have e : (((i : ℕ) : ℂ)) - ((j : ℕ) : ℂ) = (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) := by
      push_cast; ring
    rw [e, Complex.norm_intCast]
    have hne : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 := by
      intro h0
      apply hij
      apply Fin.ext
      omega
    exact_mod_cast Int.one_le_abs hne
