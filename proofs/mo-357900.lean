import OMAStatements.S_mo_357900

theorem OMA.solution : type_of% @OMA.S_mo_357900.main := by
  intro H G _ _ _ π _ hc g hg x hx
  have hord (y : H) (hy : π y = g) : orderOf y = 2 * orderOf (y ^ 2) := by
    have hd : 2 ∣ orderOf y := by
      simpa only [hy, hg] using orderOf_map_dvd π y
    rw [orderOf_pow' y (by decide : (2 : ℕ) ≠ 0), Nat.gcd_eq_right hd]
    omega
  refine ⟨?_, hord x hx, ?_⟩
  · change π (x ^ 2) = 1
    simpa only [map_pow, hx, hg] using
      (show π (x ^ 2) = 1 by
        rw [map_pow, hx]
        simpa only [hg] using pow_orderOf_eq_one g)
  · have hmap (k : π.ker) : π (x * (k : H)) = g := by
      have hk : π (k : H) = 1 := k.property
      rw [map_mul, hx, hk, mul_one]
    have hprod (k : π.ker) :
        orderOf (x * (k : H)) = 2 * orderOf (x ^ 2 * (k : H) ^ 2) := by
      have hcomm : Commute x (k : H) := Subgroup.mem_center_iff.mp (hc k.property) x
      rw [hord _ (hmap k), hcomm.mul_pow]
    apply Set.ext
    intro n
    constructor
    · rintro ⟨y, hy, hn⟩
      have hk : x⁻¹ * y ∈ π.ker := by
        change π (x⁻¹ * y) = 1
        simp [hx, hy]
      let k : π.ker := ⟨x⁻¹ * y, hk⟩
      have he : x * (k : H) = y := by
        change x * (x⁻¹ * y) = y
        simp
      exact ⟨k, (hprod k).symm.trans ((congrArg orderOf he).trans hn)⟩
    · rintro ⟨k, hn⟩
      exact ⟨x * (k : H), hmap k, (hprod k).trans hn⟩
