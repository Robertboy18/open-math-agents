import OMAStatements.S_mo_337832
import Mathlib

open OMA.S_mo_337832

theorem OMA.solution : type_of% @OMA.S_mo_337832.main := by
  intro R instR S instS J a
  classical
  constructor
  · rintro ⟨b, hb⟩ k
    exact ⟨b, hb k⟩
  · intro h
    let _ := Fintype.ofFinite S
    have aux (s : Finset S) :
        ∃ b : R, ∀ k ∈ s, a * b - 1 ∈ J k ∧ b * a - 1 ∈ J k := by
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert i s hi ih =>
        obtain ⟨u, hu⟩ := ih
        obtain ⟨v, hv₁, hv₂⟩ := h i
        refine ⟨u + v - u * a * v, ?_⟩
        intro k hk
        rw [show a * (u + v - u * a * v) - 1 =
              -((a * u - 1) * (a * v - 1)) by
                simp only [mul_sub, sub_mul, mul_add, mul_one, one_mul, mul_assoc]
                abel,
            show (u + v - u * a * v) * a - 1 =
              -((u * a - 1) * (v * a - 1)) by
                simp only [mul_sub, sub_mul, add_mul, mul_one, one_mul, mul_assoc]
                abel]
        rcases Finset.mem_insert.mp hk with he | hk
        · subst k
          exact ⟨(J i).neg_mem ((J i).mul_mem_left _ _ hv₁),
                 (J i).neg_mem ((J i).mul_mem_left _ _ hv₂)⟩
        · obtain ⟨hu₁, hu₂⟩ := hu k hk
          exact ⟨(J k).neg_mem ((J k).mul_mem_right _ _ hu₁),
                 (J k).neg_mem ((J k).mul_mem_right _ _ hu₂)⟩
    obtain ⟨b, hb⟩ := aux Finset.univ
    exact ⟨b, fun k => hb k (Finset.mem_univ k)⟩
