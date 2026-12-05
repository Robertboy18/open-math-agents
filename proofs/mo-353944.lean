import OMAStatements.S_mo_353944

open Cardinal Ordinal

lemma chain_length_bound (κ : Cardinal.{0})
    (f : Set.Iio κ.ord → Set.Iio (ω₁ : Ordinal.{0}) → Set.Iio (ω₁ : Ordinal.{0}))
    (hf : ∀ α β : Set.Iio κ.ord, α < β →
      {ξ : Set.Iio (ω₁ : Ordinal.{0}) | f β ξ ≤ f α ξ}.Finite) :
    κ ≤ 𝔠 := by
  let e : ℕ → Set.Iio (ω₁ : Ordinal.{0}) :=
    fun n => ⟨(n : Ordinal), (natCast_lt_omega0 n).trans omega0_lt_omega_one⟩
  have he : Function.Injective e := by
    intro n m h
    have h' : (n : Ordinal.{0}) = (m : Ordinal) := congrArg Subtype.val h
    exact_mod_cast h'
  let g : Set.Iio κ.ord → ℕ → Set.Iio (ω₁ : Ordinal.{0}) :=
    fun α n => f α (e n)
  have hne (α β : Set.Iio κ.ord) (hlt : α < β) : g α ≠ g β := by
    intro h
    apply Set.infinite_range_of_injective he
    apply (hf α β hlt).subset
    rintro _ ⟨n, rfl⟩
    exact (congrFun h n).symm.le
  have hg : Function.Injective g := by
    intro α β h
    rcases lt_trichotomy α β with hlt | heq | hgt
    · exact (hne α β hlt h).elim
    · exact heq
    · exact (hne β α hgt h.symm).elim
  have H := Cardinal.mk_le_of_injective hg
  have H' : Cardinal.lift.{1} κ ≤ (ℵ₁ : Cardinal.{1}) ^ ℵ₀ := by
    simpa only [Cardinal.mk_arrow, Cardinal.mk_Iio_ordinal, Cardinal.card_ord,
      Ordinal.card_omega, Cardinal.lift_uzero, Cardinal.lift_aleph,
      Ordinal.lift_one, Cardinal.mk_nat, Cardinal.lift_aleph0] using H
  apply Cardinal.lift_le_continuum.{0, 1}.mp
  calc
    Cardinal.lift.{1} κ ≤ (ℵ₁ : Cardinal.{1}) ^ ℵ₀ := H'
    _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_right Cardinal.aleph_one_le_continuum
    _ = 𝔠 := Cardinal.continuum_power_aleph0

theorem OMA.solution : type_of% @OMA.S_mo_353944.main := by
  refine ⟨chain_length_bound, ?_⟩
  intro f hf heq
  have H := chain_length_bound (ℵ_ (2 : Ordinal.{0}))
  rw [Cardinal.ord_aleph] at H
  have hc := H f hf
  rw [heq] at hc
  apply (not_le_of_gt (Cardinal.aleph_lt_aleph.mpr
    (show (1 : Ordinal.{0}) < 2 by norm_num))) hc
