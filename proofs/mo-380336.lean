import OMAStatements.S_mo_380336
import Mathlib.Tactic

open SimpleGraph OMA.S_mo_380336

theorem OMA.solution : type_of% @OMA.S_mo_380336.main := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using (CompleteBipartiteGraph.bicoloring (Fin 3) (Fin 3)).colorable
  · intro v
    rcases v with i | i <;> fin_cases i <;> decide
  · rintro ⟨c, hc, hp⟩
    have a := hc (Sum.inl 0)
    have b := hc (Sum.inl 1)
    have d := hc (Sum.inl 2)
    have e := hc (Sum.inr 0)
    have f := hc (Sum.inr 1)
    have g := hc (Sum.inr 2)
    change c (Sum.inl 0) ∈ ({1, 2} : Finset ℕ) at a
    change c (Sum.inl 1) ∈ ({1, 3} : Finset ℕ) at b
    change c (Sum.inl 2) ∈ ({2, 3} : Finset ℕ) at d
    change c (Sum.inr 0) ∈ ({1, 2} : Finset ℕ) at e
    change c (Sum.inr 1) ∈ ({1, 3} : Finset ℕ) at f
    change c (Sum.inr 2) ∈ ({2, 3} : Finset ℕ) at g
    simp only [Finset.mem_insert, Finset.mem_singleton] at a b d e f g
    have h (i j : Fin 3) : c (Sum.inl i) ≠ c (Sum.inr j) :=
      hp _ _ (by simp)
    have h00 := h 0 0
    have h01 := h 0 1
    have h02 := h 0 2
    have h10 := h 1 0
    have h11 := h 1 1
    have h12 := h 1 2
    have h20 := h 2 0
    have h21 := h 2 1
    have h22 := h 2 2
    clear hc hp h
    grind
