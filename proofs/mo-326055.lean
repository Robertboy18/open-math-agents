import OMAStatements.S_mo_326055

open MvPolynomial RingTheory.Sequence
open scoped Pointwise

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326055.main) := by
  classical
  intro H
  let A := MvPolynomial (Fin 3) ℚ
  let e : A →ₐ[ℚ] ℚ := aeval (fun _ : Fin 3 => (0 : ℚ))
  let E := (isEmptyAlgEquiv ℚ (Fin 0)).symm
  let φ := E.toAlgHom.comp e
  have heC (r : ℚ) : e (C r) = r := e.commutes r
  have hex (i : Fin 3) : e (X i) = 0 := aeval_X _ _
  have hsur : Function.Surjective φ := by
    intro p
    obtain ⟨r, rfl⟩ := E.surjective p
    exact ⟨C r, congrArg E (heC r)⟩
  let x : Fin 3 → A := X
  let a := x 1 * (1 - x 0)
  let b := x 2 * (1 - x 0)
  let f : Fin 3 → A := ![a, b, x 0]
  let I := Ideal.span (Set.range x)
  let J := Ideal.span (Set.range f)
  have hx (i : Fin 3) : x i ∈ I := Ideal.subset_span ⟨i, rfl⟩
  have hf (i : Fin 3) : f i ∈ J := Ideal.subset_span ⟨i, rfl⟩
  have hfI (i : Fin 3) : f i ∈ I := by
    fin_cases i
    · exact I.mul_mem_right _ (hx 1)
    · exact I.mul_mem_right _ (hx 2)
    · exact hx 0
  have hxJ (i : Fin 3) : x i ∈ J := by
    have h0 : x 0 ∈ J := hf 2
    have ha : a ∈ J := hf 0
    have hb : b ∈ J := hf 1
    fin_cases i
    · exact h0
    · have h := J.add_mem ha (J.mul_mem_left (x 1) h0)
      convert h using 1 <;> dsimp [a] <;> ring
    · have h := J.add_mem hb (J.mul_mem_left (x 2) h0)
      convert h using 1 <;> dsimp [b] <;> ring
  have hdiff (p : A) : p - C (e p) ∈ J := by
    induction p using MvPolynomial.induction_on with
    | C r => simp [heC]
    | add p q hp hq =>
      simpa only [map_add, add_sub_add_comm] using J.add_mem hp hq
    | mul_X p i hp =>
      simpa only [map_mul, hex, mul_zero, map_zero, sub_zero] using
        (show p * X i ∈ J from J.mul_mem_left p (hxJ i))
  have hker : J = RingHom.ker φ := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change E (e (f i)) = 0
      have hxi (j : Fin 3) : e (x j) = 0 := hex j
      fin_cases i
      · change E (e (x 1 * (1 - x 0))) = 0
        simp [hxi]
      · change E (e (x 2 * (1 - x 0))) = 0
        simp [hxi]
      · change E (e (x 0)) = 0
        simp [hxi]
    · intro p hp
      change E (e p) = 0 at hp
      have hzero : e p = 0 := E.injective (hp.trans E.map_zero.symm)
      simpa [hzero] using hdiff p
  have hreg := H ℚ 3 0 φ hsur f hfI hker
  have hw := hreg.toIsWeaklyRegular
  change IsWeaklyRegular A [a, b, x 0] at hw
  have htail := ((isWeaklyRegular_cons_iff _ _ _).mp hw).2
  have hinj := ((isWeaklyRegular_cons_iff _ _ _).mp htail).1
  let N := a • (⊤ : Submodule A A)
  have hmem : b * x 1 ∈ N := by
    apply (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    refine ⟨x 2, Submodule.mem_top, ?_⟩
    change a * x 2 = b * x 1
    dsimp only [a, b]
    ring
  have hkill : b • N.mkQ (x 1) = 0 := by
    rw [← N.mkQ.map_smul]
    exact (Submodule.Quotient.mk_eq_zero N).mpr hmem
  have hq : N.mkQ (x 1) = 0 := hinj (hkill.trans (smul_zero b).symm)
  obtain ⟨y, _, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
    ((Submodule.Quotient.mk_eq_zero N).mp hq)
  change (x 1 * (1 - x 0)) * y = x 1 at hy
  let v : A →ₐ[ℚ] ℚ := aeval (fun _ : Fin 3 => (1 : ℚ))
  have hv (i : Fin 3) : v (x i) = 1 := aeval_X _ _
  have h := congrArg v hy
  simp [hv] at h
