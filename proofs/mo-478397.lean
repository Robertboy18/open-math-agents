import OMAStatements.S_mo_478397

open OMA.S_mo_478397
open MvPolynomial

lemma cube_one_mod_two : ∀ t : ZMod 2, t ^ 3 = 1 → t = 1 := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478397.main) := by
  classical
  intro h
  let P : Finset (MvPolynomial (Option (Fin 0)) ℤ) := {2, X none ^ 3 - 1}
  have ev {R : Type} [CommRing R] (a : Fin 0 → R) (b : R) :
      (∀ p ∈ P, polyFun p a b = 0) ↔ (2 : R) = 0 ∧ b ^ 3 = 1 := by
    simp [P, polyFun, MvPolynomial.aeval_X, sub_eq_zero]
  have hz (n : ℕ) (hn : 0 < n) : HasIFP P (ZMod n) := by
    intro a b hb c hc
    obtain ⟨ht, hb'⟩ := (ev a b).mp hb
    have hc' := ((ev a c).mp hc).2
    have hd := (ZMod.natCast_eq_zero_iff 2 n).mp ht
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    have hor : n = 1 ∨ n = 2 := by omega
    rcases hor with rfl | rfl
    · exact Subsingleton.elim _ _
    · exact (cube_one_mod_two b hb').trans (cube_one_mod_two c hc').symm
  let K := GaloisField 2 2
  letI : Fintype K := Fintype.ofFinite _
  have hcard : Fintype.card K = 4 :=
    Fintype.card_eq_nat_card.trans (GaloisField.card 2 2 (by decide))
  have ht : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hf : HasIFP P K := h 0 P hz 2 2 (by decide)
  let a : Fin 0 → K := fun _ => 0
  have hall (x : K) : x = 0 ∨ x = 1 := by
    by_cases hx : x = 0
    · exact Or.inl hx
    · have hx3 := FiniteField.pow_card_sub_one_eq_one x hx
      rw [hcard] at hx3
      exact Or.inr (hf a ((ev a x).mpr ⟨ht, hx3⟩)
        ((ev a 1).mpr ⟨ht, one_pow _⟩))
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ :=
    Fintype.two_lt_card_iff.mp (show 2 < Fintype.card K by omega)
  rcases hall x with hx | hx <;> rcases hall y with hy | hy <;>
    rcases hall z with hz' | hz' <;> simp_all
