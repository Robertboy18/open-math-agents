import OMAStatements.S_arxiv_2104_00168

open OMA.S_arxiv_2104_00168

lemma OMA.mem_c (A M : Mat₂) : M ∈ centralizer A ↔ A * M = M * A := by
  simp [centralizer, LinearMap.mem_ker, sub_eq_zero]

lemma OMA.diag_comm (a b : ℂ) (hab : a ≠ b) (M : Mat₂) (h : !![a, 0; 0, b] * M = M * !![a, 0; 0, b]) :
    M 0 1 = 0 ∧ M 1 0 = 0 := by
  have h1 := congrFun (congrFun h 0) 1
  have h2 := congrFun (congrFun h 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
  have hs : a - b ≠ 0 := sub_ne_zero.2 hab
  constructor
  · have : (a - b) * M 0 1 = 0 := by linear_combination h1
    exact (mul_eq_zero.1 this).resolve_left hs
  · have : (a - b) * M 1 0 = 0 := by linear_combination -h2
    exact (mul_eq_zero.1 this).resolve_left hs

lemma OMA.jordan_comm (a : ℂ) (M : Mat₂) (h : !![a, 1; 0, a] * M = M * !![a, 1; 0, a]) :
    M 1 0 = 0 ∧ M 1 1 = M 0 0 := by
  have h1 := congrFun (congrFun h 0) 0
  have h2 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
  constructor
  · linear_combination h1
  · linear_combination h2

def OMA.e1 (a b : ℂ) (hab : a ≠ b) : centralizer !![a, 0; 0, b] ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun M := ![M.1 0 0, M.1 1 1]
  map_add' := by intro x y; ext i; fin_cases i <;> simp
  map_smul' := by intro c x; ext i; fin_cases i <;> simp
  invFun v := ⟨!![v 0, 0; 0, v 1], by
    rw [OMA.mem_c]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]⟩
  left_inv M := by
    obtain ⟨h01, h10⟩ := OMA.diag_comm a b hab M.1 ((OMA.mem_c _ _).1 M.2)
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10]
  right_inv v := by ext i; fin_cases i <;> simp

def OMA.e3 (a : ℂ) : centralizer !![a, 1; 0, a] ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun M := ![M.1 0 0, M.1 0 1]
  map_add' := by intro x y; ext i; fin_cases i <;> simp
  map_smul' := by intro c x; ext i; fin_cases i <;> simp
  invFun v := ⟨!![v 0, v 1; 0, v 0], by
    rw [OMA.mem_c]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring⟩
  left_inv M := by
    obtain ⟨h10, h11⟩ := OMA.jordan_comm a M.1 ((OMA.mem_c _ _).1 M.2)
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [h10, h11]
  right_inv v := by ext i; fin_cases i <;> simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_00168.main := by
  intro a b _ _ hab
  refine ⟨?_, ?_, ?_⟩
  · rw [(OMA.e1 a b hab).finrank_eq]; simp
  · have h : centralizer (a • (1 : Mat₂)) = ⊤ := by
      ext M; simp [OMA.mem_c]
    rw [h, finrank_top]; simp [Module.finrank_matrix]
  · rw [(OMA.e3 a).finrank_eq]; simp
