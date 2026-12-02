import OMAStatements.S_mo_75127
import Mathlib

open OMA.S_mo_75127

def moInv (A : Mat) : Prop :=
  (A 1 0 : ZMod 5) = 0 ∧ ((A 0 0 : ZMod 5) = 1 ∨ (A 0 0 : ZMod 5) = -1)

def moSub : Submonoid Mat where
  carrier := {A | moInv A}
  one_mem' := by
    change moInv 1
    norm_num [moInv, Matrix.one_apply]
  mul_mem' := by
    intro A B hA hB
    obtain ⟨ha, da⟩ := hA
    obtain ⟨hb, db⟩ := hB
    change moInv (A * B)
    simp only [moInv, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul,
      ha, hb, zero_mul, mul_zero, add_zero, zero_add, true_and]
    rcases da with h | h <;> rcases db with k | k <;> simp [h, k]

lemma moClosure : Submonoid.closure elementary ≤ moSub := by
  apply Submonoid.closure_le.mpr
  intro A h
  simp only [elementary, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with e | e | e | e | e | e <;> subst A <;>
    change moInv _ <;> unfold moInv <;> decide

def moP : Mat := !![2, -1; 5, -2]
def moQ : Mat := !![-2, 5; -1, 2]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75127.main) := by
  intro h
  have hp : moP.det = 1 := by norm_num [moP, Matrix.det_fin_two_of]
  have hq : moQ.det = 1 := by norm_num [moQ, Matrix.det_fin_two_of]
  have he : moP * smithForm * moQ = smithForm := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [moP, moQ, smithForm, Matrix.mul_apply, Fin.sum_univ_two]
  have hm := h moP moQ (hp ▸ isUnit_one) (hq ▸ isUnit_one) he
  have hi : moInv moP := moClosure hm
  have hn : ¬ moInv moP := by unfold moInv moP; decide
  exact hn hi
