import OMAStatements.S_mo_157690


open OMA.S_mo_157690

namespace MO157690

variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

lemma D_mul (d : Derivation ℂ A A) (a b : A) : d (a * b) = a * d b + b * d a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

lemma D_quadric (x : Fin n → A) (D : Fin n → Derivation ℂ A A)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (i : Fin n) :
    D i (quadric x) = x i + x i := by
  unfold quadric
  rw [map_sum]
  simp only [D_mul, hD, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

lemma D_q_mul (x : Fin n → A) (D : Fin n → Derivation ℂ A A)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (i : Fin n) (g : A) :
    D i (quadric x * g) = quadric x * D i g + g * (x i + x i) := by
  rw [D_mul, D_quadric x D hD]

lemma DD_q_mul (x : Fin n → A) (D : Fin n → Derivation ℂ A A)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (i : Fin n) (g : A) :
    D i (D i (quadric x * g)) = quadric x * D i (D i g) + 2 * g + 4 * (x i * D i g) := by
  rw [D_q_mul x D hD, map_add, D_q_mul x D hD, D_mul, map_add, hD, if_pos rfl]
  ring

lemma part1 (x : Fin n → A) (D : Fin n → Derivation ℂ A A)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (g : A) :
    laplacian D (quadric x * g) - quadric x * laplacian D g =
      2 * (n : A) * g + 4 * euler x D g := by
  unfold laplacian euler
  simp only [DD_q_mul x D hD, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma DD_x_mul (x : Fin n → A) (D : Fin n → Derivation ℂ A A)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hC : ∀ i j f, D i (D j f) = D j (D i f)) (i j : Fin n) (f : A) :
    D j (D j (x i * D i f)) =
      x i * D i (D j (D j f)) + (if j = i then 2 * D i (D i f) else 0) := by
  have h1 : D j (D j (D i f)) = D i (D j (D j f)) := by rw [hC j i f, hC j i (D j f)]
  rw [D_mul, map_add, D_mul, h1, hD]
  by_cases h : j = i
  · subst h
    simp only [if_true, mul_one]
    ring
  · simp [h]

lemma lap_euler (x : Fin n → A) (D : Fin n → Derivation ℂ A A)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hC : ∀ i j f, D i (D j f) = D j (D i f)) (f : A) :
    laplacian D (euler x D f) = 2 * laplacian D f + euler x D (laplacian D f) := by
  unfold laplacian euler
  simp only [map_sum, DD_x_mul x D hD hC, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

lemma part2 (x : Fin n → A) (D : Fin n → Derivation ℂ A A)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (hC : ∀ i j f, D i (D j f) = D j (D i f)) (w : ℂ) (f : A)
    (hf : euler x D f = w • f) :
    euler x D (laplacian D f) = (w - 2) • laplacian D f := by
  have h := lap_euler x D hD hC f
  have hl : laplacian D (w • f) = w • laplacian D f := by
    unfold laplacian
    simp only [Derivation.map_smul, Finset.smul_sum]
  rw [hf, hl] at h
  rw [sub_smul, two_smul, h]
  ring

lemma euler_sub (x : Fin n → A) (D : Fin n → Derivation ℂ A A) (f h : A) :
    euler x D (f - h) = euler x D f - euler x D h := by
  unfold euler
  simp only [map_sub, mul_sub, Finset.sum_sub_distrib]

lemma lap_sub (D : Fin n → Derivation ℂ A A) (f h : A) :
    laplacian D (f - h) = laplacian D f - laplacian D h := by
  unfold laplacian
  simp only [map_sub, Finset.sum_sub_distrib]

lemma euler_q_mul (x : Fin n → A) (D : Fin n → Derivation ℂ A A)
    (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) (g : A) :
    euler x D (quadric x * g) = quadric x * euler x D g + 2 * quadric x * g := by
  unfold euler
  have e : ∀ i, x i * (quadric x * D i g + g * (x i + x i)) =
      quadric x * (x i * D i g) + 2 * g * (x i * x i) := fun i => by ring
  simp only [D_q_mul x D hD, e, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold quadric
  ring

end MO157690

open MO157690 in
theorem OMA.solution : type_of% @OMA.S_mo_157690.main := by
  intro n A _ _ x D hD hC hreg
  refine ⟨part1 x D hD, fun w f hf => part2 x D hD hC w f hf, ?_⟩
  rintro f h hf hh ⟨g, hg⟩
  refine ⟨laplacian D g, ?_⟩
  have hE : euler x D (quadric x * g) = (2 - (n : ℂ) / 2) • (quadric x * g) := by
    rw [← hg, euler_sub, hf, hh, smul_sub]
  rw [euler_q_mul x D hD] at hE
  have hsm : quadric x * ((2 - (n : ℂ) / 2) • g) = (2 - (n : ℂ) / 2) • (quadric x * g) :=
    mul_smul_comm _ _ _
  simp only [Algebra.smul_def] at hE hsm
  have hEg : euler x D g = algebraMap ℂ A (2 - (n : ℂ) / 2) * g - 2 * g := by
    apply sub_eq_zero.mp
    apply hreg
    linear_combination hE - hsm
  have hw4 : (4 : A) * algebraMap ℂ A (2 - (n : ℂ) / 2) = 8 - 2 * (n : A) := by
    have e : (4 : ℂ) * (2 - (n : ℂ) / 2) = 8 - 2 * (n : ℂ) := by ring
    have e2 := congrArg (algebraMap ℂ A) e
    simpa [map_mul, map_sub, map_ofNat, map_natCast] using e2
  have P := part1 x D hD g
  rw [← lap_sub, hg]
  linear_combination P + 4 * hEg + g * hw4
