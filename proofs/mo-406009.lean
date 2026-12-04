import OMAStatements.S_mo_406009

open Equiv Equiv.Perm

lemma rotate_iter_val (k t : ℕ) (i : Fin k) :
    (((finRotate k ^ t) i) : ℕ) = (i.val + t) % k := by
  haveI : NeZero k := i.neZero
  induction t with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
    simp only [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add,
      Fin.coe_ofNat_eq_mod, ih, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc,
      Nat.succ_eq_add_one]

lemma flip_is_rotate_power (n m : ℕ) :
    (finAddFlip : Fin (n + m) ≃ Fin (m + n)).trans (finCongr (Nat.add_comm m n))
      = finRotate (n + m) ^ m := by
  apply Equiv.ext
  rintro ⟨k, hk⟩
  apply Fin.ext
  rw [rotate_iter_val]
  change (finAddFlip (⟨k, hk⟩ : Fin (n + m))).val = (k + m) % (n + m)
  by_cases h : k < n
  · rw [finAddFlip_apply_mk_left h, Nat.mod_eq_of_lt (by omega : k + m < n + m)]
    exact Nat.add_comm _ _
  · rw [finAddFlip_apply_mk_right (by omega : n ≤ k) hk]
    change k - n = (k + m) % (n + m)
    rw [show k + m = k - n + (n + m) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : k - n < n + m)]

theorem OMA.solution : type_of% @OMA.S_mo_406009.main := by
  intro n m
  rw [flip_is_rotate_power, map_pow, sign_finRotate, ← pow_mul]
  cases m with
  | zero => simp
  | succ m =>
    rw [show (n + (m + 1) - 1) * (m + 1) =
      n * (m + 1) + m * (m + 1) by rw [show n + (m + 1) - 1 = n + m by omega, Nat.add_mul]]
    rw [pow_add, (Nat.even_mul_succ_self m).neg_one_pow, mul_one]
