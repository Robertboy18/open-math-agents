import OMAStatements.S_mo_454078

theorem OMA.solution : type_of% @OMA.S_mo_454078.main := by
  classical
  intro G H _ _ ι _ S0 hgen v _ hninj hconv C
  by_contra hbad
  push Not at hbad
  choose A T hTC heq using hbad
  let f : ℕ → ↥C := fun n => ⟨T n, hTC n⟩
  obtain ⟨t, ht⟩ := Finite.exists_infinite_fiber f
  have hinf := Set.infinite_coe_iff.mp ht
  obtain ⟨k, hk⟩ := hinf.nonempty
  change f k = t at hk
  apply hninj k
  intro x y hxy
  obtain ⟨N, hN⟩ := hconv ({x, y} : Finset G)
  obtain ⟨m, hm, hNm⟩ := hinf.exists_gt N
  change f m = t at hm
  have hT : T m = T k := congrArg Subtype.val (hm.trans hk.symm)
  have hhom : (A m).toMonoidHom.comp (v m) = (A k).toMonoidHom.comp (v k) := by
    apply MonoidHom.eq_of_eqOn_dense hgen
    rintro _ ⟨i, rfl⟩
    exact (congrFun (heq m) i).trans ((congrFun hT i).trans (congrFun (heq k) i).symm)
  apply hN m hNm.le (by simp) (by simp)
  apply (A m).injective
  calc
    A m (v m x) = A k (v k x) := congrArg (fun p : G →* H => p x) hhom
    _ = A k (v k y) := congrArg (A k) hxy
    _ = A m (v m y) := congrArg (fun p : G →* H => p y) hhom.symm
