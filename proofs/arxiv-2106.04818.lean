import OMAStatements.S_arxiv_2106_04818

open OMA.S_arxiv_2106_04818

namespace MatrixPairProof

variable {F : Type*} [Field F]

lemma xp (a : F) (k : ℕ) : xm a ^ k = xm (a ^ k) := by
  induction k with
  | zero => simp [xm, Matrix.one_fin_two]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp [xm, Matrix.mul_fin_two]

lemma xy (a : F) : xm a * ym a = a • (1 : Matrix (Fin 2) (Fin 2) F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [xm, ym, Matrix.mul_fin_two, Matrix.one_apply]

lemma xz_sq (a : F) : (xm a * zm) ^ 2 = a • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [← xy a]
  simp [sq, xm, ym, zm, Matrix.mul_fin_two]

lemma xz_even (a : F) (k : ℕ) :
    (xm a * zm) ^ (2 * k) = a ^ k • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [pow_mul, xz_sq, smul_pow, one_pow]

lemma conjugator (A B U : Matrix (Fin 2) (Fin 2) F) (hd : U.det ≠ 0)
    (h : U * A = B * U) :
    ∃ g : Matrix.GeneralLinearGroup (Fin 2) F,
      (g : Matrix (Fin 2) (Fin 2) F) * A * ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) :
        Matrix (Fin 2) (Fin 2) F) = B := by
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero U hd
  refine ⟨g, ?_⟩
  have hh : g.val * A = B * g.val := h
  change g.val * A * g.inv = B
  rw [hh, mul_assoc, g.val_inv, mul_one]

end MatrixPairProof

open MatrixPairProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_04818.main := by
  intro F _ _ n a hcard _ hn ho
  cases n with
  | zero =>
    norm_num at hn
    omega
  | succ m =>
    have haf : a ^ (2 ^ (m+1)) = 1 := ho ▸ pow_orderOf_eq_one a
    have hsq : (a ^ (2 ^ m)) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_succ]
      exact haf
    have hn1 : a ^ (2 ^ m) ≠ 1 := by
      intro h
      have hh := orderOf_dvd_iff_pow_eq_one.mpr h
      rw [ho] at hh
      have hpos : 0 < 2 ^ m := by positivity
      have hle := Nat.le_of_dvd hpos hh
      rw [pow_succ] at hle
      omega
    have he : a ^ (2 ^ m) = -1 := (sq_eq_one_iff.mp hsq).resolve_left hn1
    have hneg : (-1 : F) ≠ 1 := he ▸ hn1
    have half : (xm a * zm) ^ (2 ^ (m + 1)) = -1 := by
      rw [pow_succ, Nat.mul_comm, xz_even, he, neg_one_smul]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro g
      rw [xy, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    · rw [xp, Nat.succ_sub_one, he]
      apply conjugator _ _ !![1, -1; 1, 1]
      · rw [Matrix.det_fin_two_of, one_mul, mul_one, sub_ne_zero]
        exact Ne.symm hneg
      · simp [xm, zm, Matrix.mul_fin_two]
    · apply orderOf_eq_prime_pow
      · rw [half]
        intro h
        apply hneg
        simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0) h
      · rw [pow_succ 2 (m+1), pow_mul, half]
        simp
    · rw [pow_succ, half, neg_one_mul]
    · apply conjugator _ _ !![1, 0; 0, -1]
      · simp [Matrix.det_fin_two_of]
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [neg_mul, xm, zm, Matrix.mul_fin_two]
