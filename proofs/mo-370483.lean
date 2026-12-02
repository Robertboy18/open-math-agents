import OMAStatements.S_mo_370483

open OMA.S_mo_370483

lemma decomposition_commutes_left {A : RingCat.{0}} {f : ℤ × ℤ →+* A}
    (h : ComesFromDecomposition f) (x : A) :
    f (1, 0) * x = x * f (1, 0) := by
  obtain ⟨B, C, e, he⟩ := h
  have he' : e (f (1, 0)) = (1, 0) := by
    simpa using he (1, 0)
  apply e.injective
  rw [map_mul, map_mul, he']
  apply Prod.ext <;> simp

def pairBoolRingHom : ℤ × ℤ →+* (Bool → ℤ) where
  toFun x i := if i then x.2 else x.1
  map_zero' := by funext i; cases i <;> rfl
  map_one' := by funext i; cases i <;> rfl
  map_add' x y := by funext i; cases i <;> rfl
  map_mul' x y := by funext i; cases i <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_370483.main := by
  let A := RingCat.of (Matrix Bool Bool ℤ)
  let f : ℤ × ℤ →+* A := (Matrix.diagonalRingHom Bool ℤ).comp pairBoolRingHom
  refine ⟨A, f, ?_⟩
  intro h
  let M : Matrix Bool Bool ℤ := fun _ _ => 1
  have hc := decomposition_commutes_left h M
  have hv := congrArg (fun X : Matrix Bool Bool ℤ => X false true) hc
  change (Matrix.diagonal (pairBoolRingHom (1, 0)) * M) false true =
    (M * Matrix.diagonal (pairBoolRingHom (1, 0))) false true at hv
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hv
  exact (by decide : ¬ ((1 : ℤ) * 1 = 1 * 0)) hv
