import OMAStatements.S_mo_451884

open OMA.S_mo_451884

abbrev OMA.qGroup451884 (N : Type) [CommMonoid N] : CommGroup (Quot (diagRel N)) where
  mul := Quot.map₂ (fun p q => p * q)
    (by
      rintro a b c ⟨n, rfl⟩
      exact ⟨n, Prod.ext (by simp [mul_assoc]) (by simp [mul_assoc])⟩)
    (by
      rintro a b c ⟨n, rfl⟩
      exact ⟨n, Prod.ext (by simp [mul_right_comm]) (by simp [mul_right_comm])⟩)
  one := Quot.mk _ (1, 1)
  inv := Quot.map (fun p => (p.2, p.1)) (by
    rintro p q ⟨n, rfl⟩
    exact ⟨n, rfl⟩)
  mul_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact congrArg (Quot.mk _) (mul_assoc a b c)
  one_mul := by
    rintro ⟨a⟩
    exact congrArg (Quot.mk _) (one_mul a)
  mul_one := by
    rintro ⟨a⟩
    exact congrArg (Quot.mk _) (mul_one a)
  mul_comm := by
    rintro ⟨a⟩ ⟨b⟩
    exact congrArg (Quot.mk _) (mul_comm a b)
  inv_mul_cancel := by
    rintro ⟨a, b⟩
    exact (Quot.sound ⟨a * b, by simp [mul_comm]⟩).symm

theorem OMA.solution : type_of% @OMA.S_mo_451884.main := by
  intro N _
  letI := OMA.qGroup451884 N
  refine ⟨OMA.qGroup451884 N, fun p q => rfl, ?_⟩
  intro G _ f
  have key : ∀ a b : N, Quot.mk (diagRel N) (a, b) * Quot.mk (diagRel N) (1, a)
      = Quot.mk (diagRel N) (1, b) := fun a b =>
    (Quot.sound ⟨a, by simp⟩).symm
  refine ⟨
    { toFun := Quot.lift (fun p => f p.2 / f p.1) (by
        rintro p q ⟨n, rfl⟩
        simp [map_mul])
      map_one' := by
        show f 1 / f 1 = 1
        simp
      map_mul' := by
        rintro ⟨a⟩ ⟨b⟩
        show f (a * b).2 / f (a * b).1 = f a.2 / f a.1 * (f b.2 / f b.1)
        simp [map_mul, div_mul_div_comm] }, ?_, ?_⟩
  · intro n
    show f n / f 1 = f n
    simp
  · intro h hh
    refine MonoidHom.ext ?_
    rintro ⟨a, b⟩
    show h (Quot.mk _ (a, b)) = f b / f a
    rw [eq_div_iff_mul_eq', ← hh a, ← hh b, ← map_mul, key]
