import OMAStatements.S_mo_368214
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_368214.main := by
  intro H _ _ _ _ Q P _ _ h
  have commpow (n : ℕ) :
      Q * P ^ (n+1) - P ^ (n+1) * Q =
        ((n+1 : ℕ) : ℂ) • (Complex.I • P ^ n) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      calc
        _ = (Q * P ^ (n+1) - P ^ (n+1) * Q) * P +
            P ^ (n+1) * (Q * P - P * Q) := by
              rw [pow_succ P (n+1)]
              noncomm_ring
        _ = ((n+1 : ℕ) : ℂ) • (Complex.I • P ^ (n+1)) +
            Complex.I • P ^ (n+1) := by
              rw [ih, h]
              simp only [smul_mul_assoc, mul_smul_comm, mul_one, ← pow_succ]
        _ = _ := by rw [Nat.cast_succ (n+1), add_smul, one_smul]
  have nz (n : ℕ) : P ^ n ≠ 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro hz
      have he := commpow n
      rw [hz, mul_zero, zero_mul, sub_zero] at he
      have hc : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      exact smul_ne_zero hc (smul_ne_zero Complex.I_ne_zero ih) he.symm
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖Q‖ * ‖P‖)
  have hb : ((n+1 : ℕ) : ℝ) * ‖P^n‖ ≤ (2 * ‖Q‖ * ‖P‖) * ‖P^n‖ := calc
    _ = ‖Q * P ^ (n+1) - P ^ (n+1) * Q‖ := by
      rw [commpow n, norm_smul, norm_smul, Complex.norm_natCast, Complex.norm_I, one_mul]
    _ ≤ ‖Q * P ^ (n+1)‖ + ‖P ^ (n+1) * Q‖ := norm_sub_le _ _
    _ ≤ ‖Q‖ * ‖P ^ (n+1)‖ + ‖P ^ (n+1)‖ * ‖Q‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = (2 * ‖Q‖) * ‖P ^ (n+1)‖ := by ring
    _ ≤ (2 * ‖Q‖) * (‖P ^ n‖ * ‖P‖) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)
    _ = _ := by ring
  have hc := (mul_le_mul_iff_of_pos_right (norm_pos_iff.mpr (nz n))).mp hb
  rw [Nat.cast_succ] at hc
  linarith
