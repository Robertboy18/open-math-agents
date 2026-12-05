import OMAStatements.S_mo_232174

namespace OMA.S_mo_232174.Aux
open OMA.S_mo_232174

lemma roots_eq : roots = {(1,0),(0,1),(1,1),(2,1),(3,1),(3,2),(-1,0),(0,-1),(-1,-1),(-2,-1),(-3,-1),(-3,-2)} := by
  decide

lemma mem_roots (v : W) : v ∈ roots ↔ v = (1,0) ∨ v = (0,1) ∨ v = (1,1) ∨ v = (2,1) ∨ v = (3,1) ∨ v = (3,2) ∨
    v = (-1,0) ∨ v = (0,-1) ∨ v = (-1,-1) ∨ v = (-2,-1) ∨ v = (-3,-1) ∨ v = (-3,-2) := by
  rw [roots_eq]; simp

lemma not_mem_roots_one (a : ℤ) (h : a < 0 ∨ 3 < a) : ((a, 1) : W) ∉ roots := by
  rw [mem_roots]; simp only [Prod.mk.injEq]; omega

lemma not_mem_roots_m2 (a : ℤ) (h : a ≠ -3) : ((a, -2) : W) ∉ roots := by
  rw [mem_roots]; simp only [Prod.mk.injEq]; omega

lemma small (j : Fin 4) (i : Fin 4) : dualCoeff (j,1) 1 i = Nat.choose j i ∧
    dualCoeff (j,1) (-1) i = Nat.choose (3-j.val) i := by
  revert j i; decide

end OMA.S_mo_232174.Aux

open OMA.S_mo_232174 OMA.S_mo_232174.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_232174.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    simp only [coord, Prod.mk.injEq] at h
    ext <;> omega
  · intro y
    refine ⟨(2*y.1+y.2, y.1+y.2), ?_⟩
    simp only [coord]; ext <;> simp <;> ring
  · intro v; simp only [pairing, coord]; ring
  · decide
  · decide
  · intro j; fin_cases j <;> simp [coord]
  · simp [coord]
  · intro j i
    by_cases hi : i < 4
    · exact small j ⟨i, hi⟩
    · have hj := j.isLt
      have h1 : Nat.choose j i = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h2 : Nat.choose (3 - j.val) i = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h1, h2]
      constructor
      · unfold dualCoeff
        rw [if_neg (not_mem_roots_one _ (by push_cast; omega))]
      · unfold dualCoeff
        rw [if_neg (not_mem_roots_one _ (by push_cast; omega))]
  · intro i hi
    constructor
    · unfold dualCoeff
      rw [if_neg (not_mem_roots_m2 _ (by push_cast; omega))]
    · unfold dualCoeff
      rw [if_neg (not_mem_roots_m2 _ (by push_cast; omega))]
