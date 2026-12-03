import OMAStatements.S_arxiv_2509_25938

open OMA.S_arxiv_2509_25938 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25938.main := by
  intro n R _ _ Q₂ _ u C X P hP hPC hk a ha
  by_contra haC
  classical
  set S := X.support.filter (fun a' => a' - a ∈ C) with hS
  have hSne : S.Nonempty := ⟨a, Finset.mem_filter.2 ⟨ha, by simp⟩⟩
  have hPne : P.support.Nonempty := Finsupp.support_nonempty_iff.2 hP
  set as := S.max' hSne
  set bs := P.support.max' hPne
  have has : as ∈ S := S.max'_mem hSne
  have hbs : bs ∈ P.support := P.support.max'_mem hPne
  have hasX : as ∈ X.support := (Finset.mem_filter.1 has).1
  have hasC : as - a ∈ C := (Finset.mem_filter.1 has).2
  have hbsC : bs ∈ C := hPC _ hbs
  have hk' : as + bs - as = bs := by abel
  have key : productCoeff Q₂ u X P (as + bs) = X as * P bs *
      (↑(u ^ (∑ i, ∑ j, ofLex as i * Q₂ i j * ofLex bs j)) : R) := by
    unfold productCoeff
    rw [Finset.sum_eq_single as]
    · rw [hk']
    · intro a' ha' hne
      by_cases hPa : P (as + bs - a') = 0
      · simp [hPa]
      · exfalso
        have hmem : as + bs - a' ∈ P.support := Finsupp.mem_support_iff.2 hPa
        have hC : as + bs - a' ∈ C := hPC _ hmem
        have ha'S : a' ∈ S := by
          refine Finset.mem_filter.2 ⟨ha', ?_⟩
          have e : a' - a = (as - a) + bs - (as + bs - a') := by abel
          rw [e]
          exact C.sub_mem (C.add_mem hasC hbsC) hC
        have h1 : a' ≤ as := S.le_max' _ ha'S
        have h2 : as + bs - a' ≤ bs := P.support.le_max' _ hmem
        have h3 : a' < as := lt_of_le_of_ne h1 hne
        have h4 := add_lt_add_of_lt_of_le h3 h2
        have e2 : a' + (as + bs - a') = as + bs := by abel
        rw [e2] at h4
        exact lt_irrefl _ h4
    · intro h; exact absurd hasX h
  have hne : productCoeff Q₂ u X P (as + bs) ≠ 0 := by
    rw [key]
    exact mul_ne_zero (mul_ne_zero (Finsupp.mem_support_iff.1 hasX)
      (Finsupp.mem_support_iff.1 hbs)) (Units.ne_zero _)
  have hkC := hk _ hne
  have hasC' : as ∈ C := by
    have h := C.sub_mem hkC hbsC
    rwa [add_sub_cancel_right] at h
  apply haC
  have h := C.sub_mem hasC' hasC
  rwa [sub_sub_cancel] at h
