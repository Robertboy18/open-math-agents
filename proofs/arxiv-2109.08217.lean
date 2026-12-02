import OMAStatements.S_arxiv_2109_08217

open OMA.S_arxiv_2109_08217

lemma orbit_K_formula {F : Type*} [Field F] {a b c : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : c * a = b ^ 2 + 1) :
    K a b = (a + c) / b := by
  have hc : c = (b ^ 2 + 1) / a := (eq_div_iff ha).2 h
  rw [hc]
  unfold K
  field_simp [ha, hb] <;> ring

lemma orbit_K_symm {F : Type*} [Field F] (a b : F) : K a b = K b a := by
  unfold K
  rw [mul_comm a b]
  ac_rfl

lemma orbit_const {F : Type*} (f : ℤ → F) (h : ∀ n, f n = f (n + 1)) :
    ∀ n, f n = f 1 := by
  intro n
  induction n using Int.induction_on with
  | zero => exact h 0
  | succ i ih => exact (h (i : ℤ)).symm.trans ih
  | pred i ih =>
    have hs := h (-(i : ℤ) - 1)
    rw [sub_add_cancel] at hs
    exact hs.trans ih

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_08217.main := by
  intro F _ x hx hr
  have form (n : ℤ) := orbit_K_formula (hx n) (hx (n + 1)) (hr n)
  let f := fun n : ℤ => K (x n) (x (n + 1))
  have step (n : ℤ) : f n = f (n + 1) := by
    change K (x n) (x (n + 1)) = K (x (n + 1)) (x (n + 1 + 1))
    rw [show n + 1 + 1 = n + 2 by omega, form n, orbit_K_symm (x (n + 1)) (x (n + 2))]
    have h : x n * x (n + 2) = x (n + 1) ^ 2 + 1 := by
      rw [mul_comm, hr n]
    rw [orbit_K_formula (hx (n + 2)) (hx (n + 1)) h, add_comm]
  have hc : ∀ n, K (x n) (x (n + 1)) = K (x 1) (x 2) := orbit_const f step
  refine ⟨hc, ?_⟩
  intro n
  rw [← hc n, form n, div_mul_cancel₀ _ (hx (n + 1))]
  ring
