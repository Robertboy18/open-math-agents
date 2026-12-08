import OMAStatements.S_mo_63306

theorem OMA.solution : type_of% @OMA.S_mo_63306.main := by
  intro W Y S R _ _ _ _ _ _ p hp hn k ε y₀ hm hy hc ext strong t
  have heq :
      (∑ s, ∑ y, ∑ w, if t s (ext w s) then p w y else 0) =
      ∑ s, ∑ w, if t s (ext w s) then (∑ y, p w y) else 0 := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w hw
    by_cases h : t s (ext w s) = true <;> simp [h]
  rw [heq]
  exact strong (fun w => ∑ y, p w y)
    (fun w => Finset.sum_nonneg (fun y _ => hp w y)) hn hm.1 t
