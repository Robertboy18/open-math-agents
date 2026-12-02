import OMAStatements.S_mo_431639

theorem mo431639_hasDeriv (a b lam t : ℝ) :
    HasDerivAt (fun t : ℝ => a * Real.exp (lam*t) + b * Real.exp (-lam*t))
      (a * (Real.exp (lam*t) * (lam * 1)) + b * (Real.exp (-lam*t) * (-lam * 1))) t := by
  have h1 : HasDerivAt (fun t : ℝ => lam * t) (lam * 1) t := (hasDerivAt_id t).const_mul lam
  have h2 : HasDerivAt (fun t : ℝ => -lam * t) (-lam * 1) t := (hasDerivAt_id t).const_mul (-lam)
  exact (h1.exp.const_mul a).add (h2.exp.const_mul b)

theorem mo431639_deriv (a b lam : ℝ) :
    deriv (fun t : ℝ => a * Real.exp (lam*t) + b * Real.exp (-lam*t)) =
      fun t => (a * lam) * Real.exp (lam*t) + (-(b * lam)) * Real.exp (-lam*t) := by
  funext t
  rw [(mo431639_hasDeriv a b lam t).deriv]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_431639.main := by
  intro a b lam x
  rw [mo431639_deriv, (mo431639_hasDeriv (a * lam) (-(b * lam)) lam x).deriv]
  ring
