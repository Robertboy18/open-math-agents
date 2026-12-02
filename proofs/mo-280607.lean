import OMAStatements.S_mo_280607

theorem OMA.solution : type_of% @OMA.S_mo_280607.main := by
  intro n h
  have h1 := congrArg (Polynomial.eval (-1)) h
  simp at h1
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; norm_num at h1
  · rw [zero_pow hn.ne'] at h1; norm_num at h1
