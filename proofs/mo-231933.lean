import OMAStatements.S_mo_231933

open OMA.S_mo_231933
open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_231933.main := by
  refine ⟨by norm_num [charge], ?_, ?_⟩
  · intro m hm
    have h : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hp : 0 < (m : ℝ) := by linarith
    have hd : 0 < (m : ℝ) * ((m : ℝ) + 1) := by positivity
    simp only [charge, Nat.cast_add, Nat.cast_one]
    refine ⟨sub_nonneg.mpr ?_, sub_lt_sub_left ?_ _, sub_lt_self _ (div_pos (by norm_num) hd)⟩
    · apply (div_le_iff₀ hd).2
      nlinarith [sq_nonneg ((m : ℝ) - 2)]
    · apply div_lt_div_of_pos_left (by norm_num) hd
      nlinarith
  · have h : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h' : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ h
    have hd : Tendsto (fun m : ℕ => (m : ℝ) * ((m : ℝ) + 1)) atTop atTop :=
      h.atTop_mul_atTop₀ h'
    have hq : Tendsto (fun m : ℕ => 6 / ((m : ℝ) * ((m : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hd
    change Tendsto (fun m : ℕ => 1 - 6 / ((m : ℝ) * ((m : ℝ) + 1))) atTop (𝓝 1)
    simpa only [sub_zero] using hq.const_sub (1 : ℝ)
