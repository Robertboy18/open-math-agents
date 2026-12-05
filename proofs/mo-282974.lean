import OMAStatements.S_mo_282974

open OMA.S_mo_282974

lemma hilbert_zero_poly : Hilbert (0 : Polynomial ℚ) := by
  refine ⟨0, ⊤, ?_, 0, ?_⟩
  · intro f hf n
    exact Submodule.mem_top
  · intro n hn
    haveI : Subsingleton (R 0 ⧸ (⊤ : Ideal (R 0))) := by
      simp [Ideal.Quotient.subsingleton_iff]
    simp [Module.finrank_zero_of_subsingleton]

theorem OMA.solution : type_of% @OMA.S_mo_282974.main := by
  intro c hc
  let z : G := ⟨0, Subsemigroup.subset_closure hilbert_zero_poly⟩
  have absorb (y : G) : y * z = z := by
    apply Subtype.ext
    change (y : Polynomial ℚ) * 0 = 0
    exact mul_zero _
  refine ⟨fun x => c x z, ?_⟩
  intro x y
  apply eq_sub_iff_add_eq.mpr
  have h := hc x y z
  rw [absorb y, add_comm (c y z) (c x z)] at h
  exact h
