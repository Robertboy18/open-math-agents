import OMAStatements.S_arxiv_2310_20245

open OMA.S_arxiv_2310_20245

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_20245.main := by
  classical
  intro V D K E _ _ t b inside residual incident supported bounded
  constructor
  · rintro ⟨d, star, hsum, hblocks⟩
    choose F hproper hbound heq using hblocks
    refine ⟨d, F, hproper, ?_⟩
    intro v
    simpa only [heq] using hsum v
  · rintro ⟨d, F, hproper, hsum⟩
    have hbound (k : K) (v : V) : degree (incident k) (F k) v ≤ b v := by
      have h := Finset.single_le_sum (f := fun i => degree (incident i) (F i) v)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ k)
      have h' := hsum v
      omega
    have hex (k : K) (v : {w : V // inside k w = true}) :
        ∃ s : Finset (Fin t), s.card = degree (incident k) (F k) v.val := by
      have h : degree (incident k) (F k) v.val ≤ (Finset.univ : Finset (Fin t)).card := by
        simpa using (hbound k v.val).trans (bounded v.val)
      obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq h
      exact ⟨s, hs⟩
    choose star hs using hex
    have heq (k : K) (v : V) :
        degree (incident k) (F k) v = starDegree (inside k) (star k) v := by
      by_cases hv : inside k v = true
      · rw [starDegree, dif_pos hv]
        exact (hs k ⟨v, hv⟩).symm
      · rw [starDegree, dif_neg hv, degree]
        apply Finset.card_eq_zero.mpr
        apply Finset.filter_eq_empty_iff.mpr
        intro e _ he
        exact hv (supported k e v he)
    refine ⟨d, star, ?_, fun k => ⟨F k, hproper k, hbound k, heq k⟩⟩
    intro v
    simpa only [heq] using hsum v
