import OMAStatements.S_mo_228350

open Set

theorem OMA.solution : type_of% @OMA.S_mo_228350.main := by
  refine ⟨fun a b f => ∀ x ∈ Icc a b, f x = f a,
    fun a b f => (b - a) * max (f a) 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b f g hab h
    have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
    constructor
    · constructor
      · intro hf x hx
        exact (h hx).symm.trans ((hf x hx).trans (h ha))
      · intro hg x hx
        exact (h hx).trans ((hg x hx).trans (h ha).symm)
    · change (b - a) * max (f a) 0 = (b - a) * max (g a) 0
      rw [h ha]
  · intro a b k hab hk
    constructor
    · intro x hx
      rfl
    · exact congrArg (fun t : ℝ => (b - a) * t) (max_eq_left hk)
  · intro a a' b' b f haa' ha'b' hb'b hf x hx
    exact (hf x ⟨haa'.trans hx.1, hx.2.trans hb'b⟩).trans
      (hf a' ⟨haa', ha'b'.trans hb'b⟩).symm
  · intro a b f g hab hf hg h
    exact mul_le_mul_of_nonneg_left (max_le_max (h a ⟨le_rfl, hab⟩) le_rfl)
      (sub_nonneg.mpr hab)
  · intro a b c f hab hbc hf
    have hb : f b = f a := hf b ⟨hab, hbc⟩
    change (c - a) * max (f a) 0 =
      (b - a) * max (f a) 0 + (c - b) * max (f b) 0
    rw [hb]
    ring
  · refine ⟨0, 1, (fun _ => 1), (fun _ => -1), by norm_num, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rfl
    · intro x hx
      rfl
    · intro x hx
      rfl
    · norm_num [Pi.add_apply, max_def]
