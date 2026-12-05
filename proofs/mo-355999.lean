import OMAStatements.S_mo_355999


open MeasureTheory

lemma OMA.mo355999_sSup_insert_zero (S : Set ℝ) (h : ∀ s ∈ S, False) :
    sSup (insert 0 S) = 0 := by
  rw [Set.subset_empty_iff.1 (fun s hs => (h s hs).elim)]
  simp

lemma OMA.mo355999_fdim_of_empty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (d : ℕ) (A : Set E) (hA : ∀ x, x ∉ A) :
    OMA.S_mo_355999.fdim d A = 0 := by
  unfold OMA.S_mo_355999.fdim
  apply OMA.mo355999_sSup_insert_zero
  rintro s ⟨_, μ, hμ, hae, _⟩
  have h0 : μ {x | ¬ x ∈ A} = 0 := ae_iff.1 hae
  have hu : {x | ¬ x ∈ A} = Set.univ := Set.eq_univ_of_forall (fun x => hA x)
  rw [hu, measure_univ] at h0
  exact one_ne_zero h0

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355999.main) := by
  intro h
  have h2 := h 2 (by norm_num) ∅ (Set.empty_subset _)
  rw [OMA.mo355999_fdim_of_empty 2 _ (fun x hx => by simp at hx),
    OMA.mo355999_fdim_of_empty 1 _ (fun x hx => by simp at hx)] at h2
  norm_num at h2
