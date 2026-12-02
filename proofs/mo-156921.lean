import OMAStatements.S_mo_156921
import Mathlib

open Finset
open OMA.S_mo_156921

theorem OMA.solution : type_of% @OMA.S_mo_156921.main := by
  intro β inst p f _ ht hd hi b z
  by_cases he : f 0 = f 1
  · have hc : ∀ i : Fin 2, f i = f 1 := Fin.forall_fin_two.2 ⟨he, rfl⟩
    have htY : ∑ i, pY p i = 1 := by
      unfold pY
      rw [Finset.sum_comm]
      exact ht
    by_cases hz : f 1 = z
    · have hall (i : Fin 2) : f i = z := (hc i).trans hz
      simp [hall, htY]
    · have hnone (i : Fin 2) : f i ≠ z := fun e => hz ((hc i).symm.trans e)
      simp [hnone]
  · have cases₂ : ∀ i : Fin 2, i = 0 ∨ i = 1 :=
      Fin.forall_fin_two.2 ⟨Or.inl rfl, Or.inr rfl⟩
    have hinj : Function.Injective f := by
      intro i j hij
      rcases cases₂ i with rfl | rfl <;> rcases cases₂ j with rfl | rfl
      · rfl
      · exact (he hij).elim
      · exact (he hij.symm).elim
      · rfl
    obtain ⟨a, d, hne⟩ := hd
    have hf : univ.filter (fun i => f i = f d) = {d} := by
      ext i
      simp [hinj.eq_iff]
    exfalso
    apply hne
    simpa [hf] using hi a (f d)
