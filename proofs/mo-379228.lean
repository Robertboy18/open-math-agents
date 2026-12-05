import OMAStatements.S_mo_379228

namespace OMA.P_mo_379228

/-- Indicator function of a finite set of integers, as a bounded continuous function. -/
def ind (S : Finset ℤ) : BoundedContinuousFunction ℤ ℝ :=
  BoundedContinuousFunction.mkOfDiscrete (fun x => if x ∈ S then (1 : ℝ) else 0) 1
    (by intro x y; split_ifs <;> norm_num)

lemma ind_apply (S : Finset ℤ) (x : ℤ) : ind S x = if x ∈ S then (1 : ℝ) else 0 := rfl

lemma ind_insert (S : Finset ℤ) (a : ℤ) (ha : a ∉ S) :
    ind (insert a S) = ind S + ind {a} := by
  ext x
  simp only [BoundedContinuousFunction.add_apply, ind_apply, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases h1 : x = a
  · subst h1; simp [ha]
  · simp [h1]

lemma L_ind_single (L : BoundedContinuousFunction ℤ ℝ →ₗ[ℝ] ℝ)
    (hinv : ∀ (f g : BoundedContinuousFunction ℤ ℝ) (k : ℤ), (∀ x, g x = f (x + k)) → L g = L f)
    (a : ℤ) : L (ind {a}) = L (ind {0}) := by
  apply hinv (ind {0}) (ind {a}) (-a)
  intro x
  simp only [ind_apply, Finset.mem_singleton]
  by_cases h : x = a
  · subst h; simp
  · have : x + -a ≠ 0 := by intro h'; apply h; linarith
    simp [h, this]

lemma L_ind (L : BoundedContinuousFunction ℤ ℝ →ₗ[ℝ] ℝ)
    (hinv : ∀ (f g : BoundedContinuousFunction ℤ ℝ) (k : ℤ), (∀ x, g x = f (x + k)) → L g = L f)
    (S : Finset ℤ) : L (ind S) = (S.card : ℝ) * L (ind {0}) := by
  induction S using Finset.induction_on with
  | empty =>
    have : ind (∅ : Finset ℤ) = 0 := by ext x; simp [ind_apply]
    simp [this]
  | insert a S ha ih =>
    rw [ind_insert S a ha, map_add, ih, L_ind_single L hinv a, Finset.card_insert_of_notMem ha]
    push_cast; ring

lemma L_mono (L : BoundedContinuousFunction ℤ ℝ →ₗ[ℝ] ℝ)
    (hpos : ∀ f : BoundedContinuousFunction ℤ ℝ, (∀ x, 0 ≤ f x) → 0 ≤ L f)
    (f g : BoundedContinuousFunction ℤ ℝ) (h : ∀ x, f x ≤ g x) : L f ≤ L g := by
  have := hpos (g - f) (fun x => by simp [BoundedContinuousFunction.sub_apply, h x])
  rw [map_sub] at this
  linarith

lemma L_ind_zero (L : BoundedContinuousFunction ℤ ℝ →ₗ[ℝ] ℝ)
    (hpos : ∀ f : BoundedContinuousFunction ℤ ℝ, (∀ x, 0 ≤ f x) → 0 ≤ L f)
    (hinv : ∀ (f g : BoundedContinuousFunction ℤ ℝ) (k : ℤ), (∀ x, g x = f (x + k)) → L g = L f)
    (h1 : L 1 = 1) : L (ind {0}) = 0 := by
  set c := L (ind {0}) with hc
  have c0 : 0 ≤ c := hpos _ (fun x => by rw [ind_apply]; split_ifs <;> norm_num)
  have hn : ∀ n : ℕ, (n : ℝ) * c ≤ 1 := by
    intro n
    have hle : L (ind (Finset.Ico (0 : ℤ) n)) ≤ L 1 :=
      L_mono L hpos _ _ (fun x => by
        rw [ind_apply, BoundedContinuousFunction.coe_one, Pi.one_apply]
        split_ifs <;> norm_num)
    rw [OMA.P_mo_379228.L_ind L hinv, h1, Int.card_Ico, sub_zero, Int.toNat_natCast] at hle
    exact hle
  by_contra hne
  have cpos : 0 < c := lt_of_le_of_ne c0 (Ne.symm hne)
  obtain ⟨n, hn'⟩ := exists_nat_gt (1 / c)
  have := hn n
  rw [div_lt_iff₀ cpos] at hn'
  linarith

end OMA.P_mo_379228


theorem OMA.solution : type_of% @OMA.S_mo_379228.main := by
  intro L hpos hinv h1
  refine ⟨?_, ?_⟩
  · intro e he
    have key : L (1 - e) = L e := by
      apply hinv e (1 - e) 1
      intro x
      rw [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.coe_one, Pi.one_apply,
        he, he]
      by_cases hx : Even x
      · have : ¬ Even (x + 1) := Int.even_add_one.not.2 (not_not.2 hx)
        simp [hx, this]
      · have : Even (x + 1) := Int.even_add_one.2 hx
        simp [hx, this]
    rw [map_sub, h1] at key
    linarith
  · intro S e he
    have : e = OMA.P_mo_379228.ind S := by ext x; rw [he, OMA.P_mo_379228.ind_apply]
    rw [this, OMA.P_mo_379228.L_ind L hinv, OMA.P_mo_379228.L_ind_zero L hpos hinv h1, mul_zero]
