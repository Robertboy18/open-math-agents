import OMAStatements.S_mo_98861

namespace OMA98861

-- Adapted from openai/math lean/OAI/Combinatorics/SumProduct/Alignment/ConstantCoefficient01.lean
-- (finite_van_der_waerden, Apache-2.0), specialised to Bool colourings of ℕ.
theorem finite_vdw_bool (H : ℕ) :
    ∃ N : ℕ, ∀ χ : ℕ → Bool,
      ∃ a b : ℕ, 0 < b ∧ a + b * H ≤ N ∧ ∀ j : ℕ, j ≤ H → χ (a + b * j) = χ a := by
  classical
  let O := ℕ × {b : ℕ // 0 < b}
  let U (o : O) : Set (ℕ → Bool) :=
    {χ | ∀ j : Fin (H+1), χ (o.1+o.2.val*j.val) = χ o.1}
  have hopen (o : O) : IsOpen (U o) := by
    rw [show U o = ⋂ j : Fin (H+1), {χ : ℕ → Bool |
      χ (o.1+o.2.val*j.val) = χ o.1} by ext χ; simp [U]]
    apply isOpen_iInter_of_finite
    intro j
    change IsOpen ((fun χ : ℕ → Bool => (χ (o.1+o.2.val*j.val), χ o.1)) ⁻¹'
      {z : Bool × Bool | z.1 = z.2})
    exact (isOpen_discrete {z : Bool × Bool | z.1 = z.2}).preimage
      ((continuous_apply (o.1+o.2.val*j.val)).prodMk (continuous_apply o.1))
  have hcover : (Set.univ : Set (ℕ → Bool)) ⊆ ⋃ o, U o := by
    intro χ _
    obtain ⟨b,hb,a,c,hc⟩ := Combinatorics.exists_mono_homothetic_copy
      (Finset.range (H+1)) (C := χ)
    have ha : χ a = c := by simpa using hc 0 (Finset.mem_range.mpr (by omega))
    refine Set.mem_iUnion.mpr ⟨(a,⟨b,hb⟩),?_⟩
    intro j
    have hj := hc j.val (Finset.mem_range.mpr j.isLt)
    simpa [nsmul_eq_mul, Nat.add_comm, ha] using hj
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover U hopen hcover
  refine ⟨T.sup (fun o => o.1+o.2.val*H), ?_⟩
  intro χ
  obtain ⟨o,ho,hco⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ χ))
  have hbound : o.1+o.2.val*H ≤ T.sup (fun o => o.1+o.2.val*H) :=
    Finset.le_sup (f := fun o : O => o.1+o.2.val*H) ho
  refine ⟨o.1, o.2.val, o.2.property, hbound, ?_⟩
  intro j hj
  exact hco ⟨j, by omega⟩

end OMA98861

theorem OMA.solution : type_of% @OMA.S_mo_98861.main := by
  intro k t hk _ht
  obtain ⟨N0, hN0⟩ := OMA98861.finite_vdw_bool (k - 1)
  refine ⟨N0, ?_⟩
  intro N color b hno
  have hN : N ≤ N0 := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨a, d, hd, hbd, hmono⟩ := hN0 (fun n => color (n + 1))
    apply hno
    refine ⟨fun i => a + 1 + d * i.val, d, color (a + 1), ?_, ?_, ?_⟩
    · intro i j hij
      have : i.val < j.val := hij
      show a + 1 + d * i.val < a + 1 + d * j.val
      have := Nat.mul_lt_mul_of_pos_left this hd
      omega
    · intro i
      have hi : i.val ≤ k - 1 := by have := i.isLt; omega
      refine ⟨by show 1 ≤ a + 1 + d * i.val; omega, ?_, ?_⟩
      · have := Nat.mul_le_mul_left d hi
        show a + 1 + d * i.val ≤ N
        omega
      · have := hmono i.val hi
        show color (a + 1 + d * i.val) = color (a + 1)
        simpa [Nat.add_right_comm] using this
    · intro i j hij
      right
      show a + 1 + d * j.val - (a + 1 + d * i.val) = d
      rw [hij, Nat.mul_succ]
      omega
  calc (OMA.S_mo_98861.starts N t color b).card
      ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
    _ = N := by simp
    _ ≤ N0 := hN
