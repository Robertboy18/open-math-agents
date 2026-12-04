import OMAStatements.S_oeis_a246535

open OMA.S_oeis_a246535

lemma OMA.aux_small (b n m : ℕ) (hb : 2 ≤ b) (h : m < b ^ n) : distinct b m ≤ n := by
  unfold distinct
  exact (List.toFinset_card_le _).trans ((Nat.digits_length_le_iff (by omega) m).mpr h)

lemma OMA.aux_good : Good 6 2610787117 := by
  intro b hb
  by_cases h : 38 ≤ b
  · apply OMA.aux_small b 6 _ hb
    calc 2610787117 < 38 ^ 6 := by norm_num
      _ ≤ b ^ 6 := Nat.pow_le_pow_left h 6
  · have h37 : b ≤ 37 := by omega
    interval_cases b <;> (unfold distinct; norm_num)

theorem OMA.solution : type_of% @OMA.S_oeis_a246535.main := by
  refine ⟨fun n m hn => ⟨fun h b hb _ => h b hb, fun h b hb => ?_⟩, OMA.aux_good, ?_, ?_, ?_⟩
  · by_cases hm : b ^ n ≤ m
    · exact h b hb hm
    · exact OMA.aux_small b n m hb (by omega)
  · intro h
    have := h 8 (by norm_num)
    revert this
    unfold distinct; norm_num
  · unfold distinct; norm_num
  · unfold distinct; norm_num
