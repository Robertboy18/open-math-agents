import OMAStatements.S_mo_403540

namespace OMA.P_mo_403540

variable {A : Type*} [CStarAlgebra A]

lemma key1 (v p : A) (hp : p * p = p) (hps : star p = p) (hv : star v * v = p) :
    v * p = v := by
  have h : star (v - v * p) * (v - v * p) = 0 := by
    have e : star (v - v * p) * (v - v * p)
        = star v * v - star v * v * p - p * (star v * v) + p * (star v * v) * p := by
      simp only [star_sub, star_mul, hps]; noncomm_ring
    rw [e, hv, hp, hp]; simp
  have h2 := (CStarRing.star_mul_self_eq_zero_iff _).1 h
  exact (sub_eq_zero.1 h2).symm

lemma key2 (v p : A) (hp : p * p = p) (hps : star p = p) (hv : star v * v = 1 - p) :
    v * p = 0 := by
  have h : star (v * p) * (v * p) = 0 := by
    have e : star (v * p) * (v * p) = p * (star v * v) * p := by
      simp only [star_mul, hps]; noncomm_ring
    rw [e, hv, mul_sub, mul_one, hp, sub_self, zero_mul]
  exact (CStarRing.star_mul_self_eq_zero_iff _).1 h

lemma fwd (u p : A) (h1 : star u * u = 1) (h2 : u * star u = 1) (hp : p * p = p)
    (hps : star p = p) :
    (∃ v : A, star v * v = p ∧ v * star v = u * p * star u) ∧
      (∃ w : A, star w * w = 1 - p ∧ w * star w = 1 - u * p * star u) := by
  have hp1 : (1 - p) * (1 - p) = 1 - p := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hp, sub_self, sub_zero]
  have hps1 : star (1 - p) = 1 - p := by rw [star_sub, star_one, hps]
  refine ⟨⟨u * p, ?_, ?_⟩, ⟨u * (1 - p), ?_, ?_⟩⟩
  · have e : star (u * p) * (u * p) = p * (star u * u) * p := by
      simp only [star_mul, hps]; noncomm_ring
    rw [e, h1, mul_one, hp]
  · have e : u * p * star (u * p) = u * (p * p) * star u := by
      simp only [star_mul, hps]; noncomm_ring
    rw [e, hp]
  · have e : star (u * (1 - p)) * (u * (1 - p)) = (1 - p) * (star u * u) * (1 - p) := by
      rw [star_mul, hps1]; simp only [mul_assoc]
    rw [e, h1, mul_one, hp1]
  · have e : u * (1 - p) * star (u * (1 - p)) = u * ((1 - p) * (1 - p)) * star u := by
      rw [star_mul, hps1]; simp only [mul_assoc]
    have e2 : u * (1 - p) * star u = u * star u - u * p * star u := by noncomm_ring
    rw [e, hp1, e2, h2]

lemma bwd (v w p q : A) (hp : p * p = p) (hps : star p = p) (hq : q * q = q)
    (hqs : star q = q) (hv1 : star v * v = p) (hv2 : v * star v = q)
    (hw1 : star w * w = 1 - p) (hw2 : w * star w = 1 - q) :
    star (v + w) * (v + w) = 1 ∧ (v + w) * star (v + w) = 1 ∧
      (v + w) * p * star (v + w) = q := by
  have vp : v * p = v := key1 v p hp hps hv1
  have wp : w * p = 0 := key2 w p hp hps hw1
  have svq : star v * q = star v := key1 (star v) q hq hqs (by rw [star_star]; exact hv2)
  have swq : star w * q = 0 := key2 (star w) q hq hqs (by rw [star_star]; exact hw2)
  have qv : q * v = v := by
    have := congrArg star svq
    rwa [star_mul, star_star, hqs] at this
  have qw : q * w = 0 := by
    have := congrArg star swq
    rwa [star_mul, star_star, hqs, star_zero] at this
  have pv : p * star v = star v := by
    have := congrArg star vp
    rwa [star_mul, hps] at this
  have pw : p * star w = 0 := by
    have := congrArg star wp
    rwa [star_mul, hps, star_zero] at this
  have a1 : star v * w = 0 := by
    calc star v * w = star v * q * w := by rw [svq]
      _ = star v * (q * w) := mul_assoc _ _ _
      _ = 0 := by rw [qw, mul_zero]
  have a2 : star w * v = 0 := by
    calc star w * v = star w * (q * v) := by rw [qv]
      _ = star w * q * v := (mul_assoc _ _ _).symm
      _ = 0 := by rw [swq, zero_mul]
  have a3 : v * star w = 0 := by
    calc v * star w = v * p * star w := by rw [vp]
      _ = v * (p * star w) := mul_assoc _ _ _
      _ = 0 := by rw [pw, mul_zero]
  have a4 : w * star v = 0 := by
    calc w * star v = w * (p * star v) := by rw [pv]
      _ = w * p * star v := (mul_assoc _ _ _).symm
      _ = 0 := by rw [wp, zero_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [star_add, add_mul, mul_add, mul_add, hv1, a1, a2, hw1]; abel
  · rw [star_add, add_mul, mul_add, mul_add, hv2, a3, a4, hw2]; abel
  · rw [add_mul, vp, wp, add_zero, star_add, mul_add, hv2, a3, add_zero]

end OMA.P_mo_403540

theorem OMA.solution : type_of% @OMA.S_mo_403540.main := by
  intro A _ p q hp hq
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact OMA.P_mo_403540.fwd u p hu.1 hu.2 hp.isIdempotentElem hp.isSelfAdjoint
  · rintro ⟨⟨v, hv1, hv2⟩, ⟨w, hw1, hw2⟩⟩
    obtain ⟨h1, h2, h3⟩ := OMA.P_mo_403540.bwd v w p q hp.isIdempotentElem hp.isSelfAdjoint
      hq.isIdempotentElem hq.isSelfAdjoint hv1 hv2 hw1 hw2
    exact ⟨v + w, ⟨h1, h2⟩, h3⟩
