import OMAStatements.S_mo_208168

theorem OMA.solution : type_of% @OMA.S_mo_208168.main := by
  intro n L h hh
  refine ⟨(fun q => if q = 0 then id else fun _ => (0 : ℝ)),
    (fun _ p => h p), ?_, (fun _ p => hh p), ?_⟩
  · intro q
    by_cases hq : q = 0
    · simpa only [if_pos hq] using (LipschitzWith.id : LipschitzWith 1 (@id ℝ))
    · simpa only [if_neg hq] using
        (LipschitzWith.const' (0 : ℝ) : LipschitzWith 1 (fun _ : ℝ => (0 : ℝ)))
  · intro x
    simp [Fin.sum_univ_succ]
