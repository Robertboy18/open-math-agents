import OMAStatements.S_mo_136781

open OMA.S_mo_136781
open Real

lemma pow_ratio_support {x y p : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    y ^ p ≤ x ^ p * (1 + p * (y / x - 1)) := by
  have hn : 0 ≤ y / x := div_nonneg hy hx.le
  have h := rpow_one_add_le_one_add_mul_self (s := y / x - 1) (by linarith) hp hp'
  rw [show 1 + (y / x - 1) = y / x by ring, Real.div_rpow hy hx.le] at h
  simpa only [mul_comm (x ^ p)] using
    (div_le_iff₀ (Real.rpow_pos_of_pos hx p)).mp h

theorem OMA.solution : type_of% @OMA.S_mo_136781.main := by
  intro ι _ _ _ a b γ hγ hγ' ha hb
  classical
  let F := (Finset.univ : Finset (Finset ι)).filter Finset.Nonempty
  have hF : F.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.univ_nonempty⟩⟩
  obtain ⟨S, hSF, hmax⟩ := Finset.exists_max_image F (score a b γ) hF
  have hS : S.Nonempty := (Finset.mem_filter.mp hSF).2
  have hopt (T : Finset ι) (hT : T.Nonempty) : score a b γ T ≤ score a b γ S :=
    hmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
  refine ⟨S, hS, hopt, ?_⟩
  let A := ∑ i ∈ S, a i
  let B := ∑ i ∈ S, b i
  have hA : 0 < A := Finset.sum_pos (fun i _ => ha i) hS
  have hB : 0 < B := Finset.sum_pos (fun i _ => hb i) hS
  have hP := Real.rpow_pos_of_pos hB γ
  let c := A / B ^ γ
  have hc : 0 ≤ c := (div_pos hA hP).le
  have hcA : c * B ^ γ = A := div_mul_cancel₀ _ hP.ne'
  let k := A * γ / B
  have bound (T : Finset ι) :
      (∑ i ∈ T, a i) ≤ A + k * ((∑ i ∈ T, b i) - B) := by
    let Y := ∑ i ∈ T, b i
    have hY : 0 ≤ Y := Finset.sum_nonneg (fun i _ => (hb i).le)
    have h0 : (∑ i ∈ T, a i) ≤ c * Y ^ γ := by
      by_cases hT : T.Nonempty
      · have hpY : 0 < Y := Finset.sum_pos (fun i _ => hb i) hT
        exact (div_le_iff₀ (Real.rpow_pos_of_pos hpY γ)).mp (hopt T hT)
      · have he := Finset.not_nonempty_iff_eq_empty.mp hT
        simp [Y, he, Real.zero_rpow hγ.ne']
    calc
      (∑ i ∈ T, a i) ≤ c * Y ^ γ := h0
      _ ≤ c * (B ^ γ * (1 + γ * (Y / B - 1))) :=
        mul_le_mul_of_nonneg_left (pow_ratio_support hB hY hγ.le hγ'.le) hc
      _ = A + k * (Y - B) := by
        rw [← mul_assoc, hcA]
        dsimp only [k]
        field_simp [hB.ne']
        <;> ring
  intro i hi j hj
  have hplus := bound (insert j S)
  rw [Finset.sum_insert hj, Finset.sum_insert hj] at hplus
  change a j + A ≤ A + k * (b j + B - B) at hplus
  have hminus := bound (S.erase i)
  have hea : (∑ t ∈ S.erase i, a t) = A - a i :=
    eq_sub_of_add_eq (S.sum_erase_add a hi)
  have heb : (∑ t ∈ S.erase i, b t) = B - b i :=
    eq_sub_of_add_eq (S.sum_erase_add b hi)
  rw [hea, heb] at hminus
  apply le_trans (b := k)
  · apply (div_le_iff₀ (hb j)).mpr
    linarith
  · apply (le_div_iff₀ (hb i)).mpr
    linarith
