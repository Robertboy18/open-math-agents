import OMAStatements.S_mo_488551
import Mathlib.Tactic

private lemma oma_product_form {K : Type} [Field K] (a b c : K) :
    !![1, a; 0, 1] * !![1, b; 0, 1] * !![1, 0; c, 1] =
      !![1 + (a + b) * c, a + b; c, 1] := by
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp [add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_488551.main := by
  intro K inst
  constructor
  · apply Set.ext
    intro g
    constructor
    · rintro ⟨⟨a, b, c⟩, rfl⟩
      constructor
      · dsimp only
        rw [oma_product_form, Matrix.det_fin_two_of]
        ring
      · dsimp only
        rw [oma_product_form]
        rfl
    · rintro ⟨hd, h₁₁⟩
      rw [Matrix.det_fin_two, h₁₁, mul_one] at hd
      have h₀₀ : 1 + g 0 1 * g 1 0 = g 0 0 :=
        (sub_eq_iff_eq_add.mp hd).symm
      refine ⟨(g 0 1, 0, g 1 0), ?_⟩
      dsimp only
      rw [oma_product_form, add_zero]
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> first | rfl | exact h₀₀ | exact h₁₁.symm
  · constructor
    · simp [Matrix.det_fin_two_of]
    · intro a b c h
      rw [oma_product_form] at h
      have hz : (1 : K) = 0 :=
        congrArg (fun g : Matrix (Fin 2) (Fin 2) K => g 1 1) h
      exact one_ne_zero hz
