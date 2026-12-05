import OMAStatements.S_mo_195560

theorem OMA.solution : type_of% @OMA.S_mo_195560.main := by
  intro X E S _ _ _ r p dx de ds H D K z h k t n m hK hH hrH hrD hD hz hp hpz hn hm
  subst hn
  have hm' : m = 10*h^2 - t + k*(5*h+k) := by linear_combination hm
  subst hm'
  have h1 : K^4 = (625:ℤ) • H^4 + D * (-500 * H^3 + 150 * D * H^2 - 20 * D^2 * H + D^3) := by
    rw [hK, zsmul_eq_mul]; push_cast; ring
  have hB : ((-65:ℤ) • h^2 + (15:ℤ) • (h*k) - t : S) = -65 * h^2 + 15 * (h*k) - t := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have hra : r (-500 * H^3 + 150 * D * H^2 - 20 * D^2 * H + D^3)
      = p (-500 * h^3 + 20 * h * (10*h^2 - t + k*(5*h+k)) - (5*h+k) * (10*h^2 - t + k*(5*h+k)))
        + p ((-65:ℤ) • h^2 + (15:ℤ) • (h*k) - t) * z := by
    rw [hB]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hrH, hrD] at hz ⊢
    linear_combination (-20 * p h - z + 5 * p h + p k) * hz
  rw [h1, map_add, map_zsmul, hH, hD, hra, map_add, hp, hpz, map_sub, map_add, map_zsmul, map_zsmul]
  simp only [smul_eq_mul]
  ring
