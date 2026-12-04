import OMAStatements.S_mo_244369

open Filter Finset

lemma S244369_key (β : ℝ) (hβ : 0 < β) (n : ℕ) :
    (n : ℝ) ≤ (((β * Real.log 2) ^ (β⁻¹ : ℝ))⁻¹) * (2 : ℝ) ^ ((n : ℝ) ^ β) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < β * Real.log 2 := mul_pos hβ hl
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hy : 0 ≤ (n : ℝ) ^ β := Real.rpow_nonneg hn β
  have h1 : (n : ℝ) ^ β * (β * Real.log 2) ≤ Real.exp ((n : ℝ) ^ β * (β * Real.log 2)) := by
    linarith [Real.add_one_le_exp ((n : ℝ) ^ β * (β * Real.log 2))]
  have h2 : (n : ℝ) ^ β ≤ Real.exp ((n : ℝ) ^ β * (β * Real.log 2)) / (β * Real.log 2) := by
    rw [le_div_iff₀ hc]; exact h1
  have h3 := Real.rpow_le_rpow hy h2 (inv_pos.mpr hβ).le
  rw [Real.rpow_rpow_inv hn hβ.ne', Real.div_rpow (Real.exp_pos _).le hc.le,
    ← Real.exp_mul] at h3
  have h4 : (n : ℝ) ^ β * (β * Real.log 2) * β⁻¹ = Real.log 2 * (n : ℝ) ^ β := by
    field_simp
  rw [h4, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h3
  rw [div_eq_inv_mul] at h3
  exact h3

lemma S244369_mem_support {F : Type} [Field F] {ι : Type} [Fintype ι] (w : ι → F) (i : ι) :
    i ∈ OMA.S_mo_244369.support w ↔ w i ≠ 0 := by
  simp [OMA.S_mo_244369.support]

lemma S244369_zmod (x : ZMod 2) (h : x ≠ 0) : x = 1 := by
  revert x; decide

lemma S244369_w1 {n : ℕ} (w : Fin n → ZMod 2) (h : OMA.S_mo_244369.weight w = 1) :
    ∃ i, w = Pi.single i 1 := by
  unfold OMA.S_mo_244369.weight at h
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  refine ⟨i, ?_⟩
  funext j
  by_cases hj : j = i
  · subst hj
    have : j ∈ OMA.S_mo_244369.support w := by rw [hi]; simp
    rw [S244369_mem_support] at this
    simp [S244369_zmod _ this]
  · have : j ∉ OMA.S_mo_244369.support w := by rw [hi]; simpa using hj
    rw [S244369_mem_support] at this
    simp only [ne_eq, not_not] at this
    simp [this, hj]

lemma S244369_single {n : ℕ} (i : Fin n) :
    OMA.S_mo_244369.weight (Pi.single i (1 : ZMod 2)) = 1 := by
  unfold OMA.S_mo_244369.weight
  rw [Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  rw [S244369_mem_support]
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

theorem OMA.solution : type_of% @OMA.S_mo_244369.main := by
  intro α β hβ hβα hα
  refine ⟨ZMod 2, inferInstance, inferInstance, fun t => t, fun t => ⊤, fun _ => 1, ?_⟩
  refine ⟨tendsto_id, 1, 1, ((β * Real.log 2) ^ (β⁻¹ : ℝ))⁻¹, 1, one_pos, le_refl _, one_pos,
    ?_, one_pos, ?_⟩
  · have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact inv_pos.mpr (Real.rpow_pos_of_pos (mul_pos hβ hl) _)
  filter_upwards [eventually_ge_atTop 1] with t ht
  intro n
  have hn : 1 ≤ n := ht
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [finrank_top, Module.finrank_fin_fun]; simp [n]
  · exact ⟨Pi.single (⟨0, hn⟩ : Fin n) 1, Submodule.mem_top, by simp, S244369_single _⟩
  · intro w _ hw
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    exact Finset.card_pos.mpr ⟨i, (S244369_mem_support w i).mpr hi⟩
  · have : (1 : ℝ) ≤ (n : ℝ) ^ α :=
      Real.one_le_rpow (by exact_mod_cast hn) (by linarith)
    simpa using this
  · have hsub : {w : OMA.S_mo_244369.Word (ZMod 2) n |
        w ∈ (⊤ : OMA.S_mo_244369.Code (ZMod 2) n) ∧ OMA.S_mo_244369.weight w = 1} ⊆
        (fun i : Fin n => (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2)) '' Set.univ := by
      rintro w ⟨_, hw⟩
      obtain ⟨i, rfl⟩ := S244369_w1 w hw
      exact ⟨i, Set.mem_univ _, rfl⟩
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 := Set.ncard_image_le (f := fun i : Fin n => (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2))
      (Set.toFinite (Set.univ : Set (Fin n)))
    have h3 : (Set.univ : Set (Fin n)).ncard = n := by
      rw [Set.ncard_univ]; simp
    have h4 : OMA.S_mo_244369.multiplicity (⊤ : OMA.S_mo_244369.Code (ZMod 2) n) 1 ≤ n := by
      unfold OMA.S_mo_244369.multiplicity
      omega
    calc ((OMA.S_mo_244369.multiplicity (⊤ : OMA.S_mo_244369.Code (ZMod 2) n) 1 : ℕ) : ℝ)
        ≤ (n : ℝ) := by exact_mod_cast h4
      _ ≤ _ := S244369_key β hβ n
  · have h1 : OMA.S_mo_244369.symmetries (⊤ : OMA.S_mo_244369.Code (ZMod 2) n) = n.factorial := by
      unfold OMA.S_mo_244369.symmetries
      have : {σ : Equiv.Perm (Fin n) | ∀ w : OMA.S_mo_244369.Word (ZMod 2) n,
          w ∈ (⊤ : OMA.S_mo_244369.Code (ZMod 2) n) ↔ w ∘ σ ∈ (⊤ : OMA.S_mo_244369.Code (ZMod 2) n)}
          = Set.univ := by
        ext σ; simp
      rw [this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rw [h1, one_mul]
    exact_mod_cast Nat.factorial_le (Nat.sub_le _ _)
