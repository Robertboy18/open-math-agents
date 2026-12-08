import OMAStatements.S_mo_403700

namespace OMA.S_mo_403700

lemma aux_le {a b : ℚ} (h : a ≤ b) (s : 0 < a ∨ b < 0) : b⁻¹ ≤ a⁻¹ := by
  rcases s with s | s
  · exact inv_anti₀ s h
  · exact (inv_le_inv_of_neg s (lt_of_le_of_lt h s)).2 h

lemma aux_lt {a b : ℚ} (h : a < b) (s : 0 < a ∨ b < 0) : b⁻¹ < a⁻¹ := by
  rcases s with s | s
  · exact (inv_lt_inv₀ (lt_trans s h) s).2 h
  · exact (inv_lt_inv_of_neg s (lt_trans h s)).2 h

def tt (i : I) : I :=
  ⟨i.r⁻¹, i.l⁻¹, aux_lt i.lt i.sep, by
    rcases i.sep with s | s
    · exact Or.inl (inv_pos.2 (lt_trans s i.lt))
    · exact Or.inr (inv_lt_zero.2 (lt_trans i.lt s))⟩

lemma tt_inv (i : I) : tt (tt i) = i := by
  cases i
  simp [tt]

lemma tt_inside {i j : I} (h : Inside i j) : Inside (tt i) (tt j) := by
  obtain ⟨h1, h2⟩ := h
  have hi := i.lt
  constructor
  · show j.r⁻¹ ≤ i.r⁻¹
    apply aux_le h2
    rcases j.sep with s | s
    · left; linarith
    · right; exact s
  · show i.l⁻¹ ≤ j.l⁻¹
    apply aux_le h1
    rcases j.sep with s | s
    · left; exact s
    · right; linarith

lemma tt_wayin {i j : I} (h : WayIn i j) : WayIn (tt i) (tt j) := by
  obtain ⟨h1, h2⟩ := h
  have hi := i.lt
  constructor
  · show j.r⁻¹ < i.r⁻¹
    apply aux_lt h2
    rcases j.sep with s | s
    · left; linarith
    · right; exact s
  · show i.l⁻¹ < j.l⁻¹
    apply aux_lt h1
    rcases j.sep with s | s
    · left; exact s
    · right; linarith

lemma tt_inside' {k i : I} (h : Inside k (tt i)) : Inside (tt k) i := by
  have := tt_inside h
  rwa [tt_inv] at this

lemma tt_wayin' {k i : I} (h : WayIn k (tt i)) : WayIn (tt k) i := by
  have := tt_wayin h
  rwa [tt_inv] at this

def nn {F : Type} [Order.Frame F] (m : Model F) : Model F where
  v := fun i => m.v (tt i)
  total := by
    have hs : Function.Surjective tt := fun i => ⟨tt i, tt_inv i⟩
    rw [hs.iSup_comp m.v]
    exact m.total
  mono := fun i j h => m.mono _ _ (tt_inside h)
  inter := by
    intro i j
    refine (m.inter _ _).trans (iSup₂_le fun k hk => ?_)
    have e : m.v k = m.v (tt (tt k)) := by rw [tt_inv]
    rw [e]
    exact le_iSup₂ (f := fun (k : I) (_ : Inside k i ∧ Inside k j) => m.v (tt k)) (tt k)
      ⟨tt_inside' hk.1, tt_inside' hk.2⟩
  round := by
    intro i
    refine (m.round _).trans (iSup₂_le fun k hk => ?_)
    have e : m.v k = m.v (tt (tt k)) := by rw [tt_inv]
    rw [e]
    exact le_iSup₂ (f := fun (k : I) (_ : WayIn k i) => m.v (tt k)) (tt k) (tt_wayin' hk)
  glue := by
    intro i j k h1 h2 h3
    rw [sup_comm]
    refine m.glue (tt j) (tt i) (tt k) ?_ ?_ ?_
    · show j.r⁻¹ = k.r⁻¹
      rw [h2]
    · show i.l⁻¹ = k.l⁻¹
      rw [h1]
    · show i.r⁻¹ < j.l⁻¹
      apply aux_lt h3
      have hi := i.lt
      have hk := k.lt
      rcases k.sep with s | s
      · rcases j.sep with s' | s'
        · left; exact s'
        · exfalso; linarith
      · right
        rcases i.sep with s' | s'
        · exfalso; linarith
        · exact s'

end OMA.S_mo_403700

theorem OMA.solution : type_of% @OMA.S_mo_403700.main :=
  ⟨OMA.S_mo_403700.tt, fun _ => ⟨rfl, rfl⟩, OMA.S_mo_403700.tt_inv,
    fun _ _ m => ⟨OMA.S_mo_403700.nn m, fun _ => rfl⟩⟩
