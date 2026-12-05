import OMAStatements.S_mo_376294

namespace OMA.MO376294

variable {L M : Type*} [Group L] [Group M]

theorem br_one (br : M → M → L)
    (hA : ∀ m m' m'' : M, br (m * m') m'' = br (m * m' * m⁻¹) (m * m'' * m⁻¹) * br m m'')
    (x : M) : br 1 x = 1 := by
  have h := hA 1 1 x
  simp only [mul_one, inv_one, one_mul] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem br_mul_right (br : M → M → L)
    (hS : ∀ m m' : M, br m' m = (br m m')⁻¹)
    (hA : ∀ m m' m'' : M, br (m * m') m'' = br (m * m' * m⁻¹) (m * m'' * m⁻¹) * br m m'')
    (m x y : M) : br m (x * y) = br m x * br (x * m * x⁻¹) (x * y * x⁻¹) := by
  rw [hS (x * y) m, hA x y m, mul_inv_rev, ← hS, ← hS]

theorem equivar (f : L →* M) (br : M → M → L)
    (hF : ∀ m m' : M, f (br m m') = m * m' * m⁻¹ * m'⁻¹) (m : M) (l : L) :
    f (br m (f l) * l) = m * f l * m⁻¹ := by
  rw [map_mul, hF]; group

theorem key (f : L →* M) (br : M → M → L)
    (hF : ∀ m m' : M, f (br m m') = m * m' * m⁻¹ * m'⁻¹)
    (hL : ∀ l l' : L, br (f l) (f l') = l * l' * l⁻¹ * l'⁻¹)
    (hA : ∀ m m' m'' : M, br (m * m') m'' = br (m * m' * m⁻¹) (m * m'' * m⁻¹) * br m m'')
    (m : M) (l l' : L) :
    br (f l * m * (f l)⁻¹) (f l * f l' * (f l)⁻¹) = l * br m (f l') * l⁻¹ := by
  have h1 := hA (f l) m (f l')
  have h2 := hA m (m⁻¹ * f l * m) (f l')
  have e1 : m * (m⁻¹ * f l * m) = f l * m := by group
  rw [e1, mul_inv_cancel_right, ← equivar f br hF m l', hL] at h2
  rw [hL] at h1
  have hX := eq_mul_inv_of_mul_eq h1.symm
  rw [hX, h2]; group

theorem comp (f : L →* M) (br : M → M → L)
    (hF : ∀ m m' : M, f (br m m') = m * m' * m⁻¹ * m'⁻¹)
    (hA : ∀ m m' m'' : M, br (m * m') m'' = br (m * m' * m⁻¹) (m * m'' * m⁻¹) * br m m'')
    (c m : M) (l : L) :
    br (c * m) (f l) * l = br c (f (br m (f l) * l)) * (br m (f l) * l) := by
  have h := hA m (m⁻¹ * c * m) (f l)
  have e1 : m * (m⁻¹ * c * m) = c * m := by group
  rw [e1, mul_inv_cancel_right] at h
  rw [equivar f br hF, h, mul_assoc]

def aut (f : L →* M) (br : M → M → L)
    (hF : ∀ m m' : M, f (br m m') = m * m' * m⁻¹ * m'⁻¹)
    (hL : ∀ l l' : L, br (f l) (f l') = l * l' * l⁻¹ * l'⁻¹)
    (hS : ∀ m m' : M, br m' m = (br m m')⁻¹)
    (hA : ∀ m m' m'' : M, br (m * m') m'' = br (m * m' * m⁻¹) (m * m'' * m⁻¹) * br m m'')
    (m : M) : MulAut L where
  toFun l := br m (f l) * l
  invFun l := br m⁻¹ (f l) * l
  left_inv l := by
    show br m⁻¹ (f (br m (f l) * l)) * (br m (f l) * l) = l
    rw [← comp f br hF hA, inv_mul_cancel, br_one br hA, one_mul]
  right_inv l := by
    show br m (f (br m⁻¹ (f l) * l)) * (br m⁻¹ (f l) * l) = l
    rw [← comp f br hF hA, mul_inv_cancel, br_one br hA, one_mul]
  map_mul' l l' := by
    show br m (f (l * l')) * (l * l') = br m (f l) * l * (br m (f l') * l')
    rw [map_mul, br_mul_right br hS hA, key f br hF hL hA]
    group

end OMA.MO376294

theorem OMA.solution : type_of% @OMA.S_mo_376294.main := by
  intro L M _ _ f br hF hL hS hA
  refine ⟨MonoidHom.mk' (fun m => OMA.MO376294.aut f br hF hL hS hA m) ?_, ?_, ?_, ?_⟩
  · intro c m
    ext l
    exact OMA.MO376294.comp f br hF hA c m l
  · intro m l
    rfl
  · intro m l
    exact OMA.MO376294.equivar f br hF m l
  · intro l l'
    show br (f l) (f l') * l' = _
    rw [hL]; group
