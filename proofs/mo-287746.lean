import OMAStatements.S_mo_287746

open OMA.S_mo_287746

lemma regular_local_equiv {S : Type*} [Semigroup S] (b : S) :
    StronglyRegular b ↔ LocalUnit b := by
  constructor
  · rintro ⟨x, y, hx, hy⟩
    let e := b * x
    have hey : e = y * b := calc
      e = (y * (b * b)) * x := congrArg (· * x) hy
      _ = y * ((b * b) * x) := mul_assoc _ _ _
      _ = y * b := congrArg (y * ·) hx.symm
    have heb : e * b = b := calc
      e * b = (y * b) * b := congrArg (· * b) hey
      _ = y * (b * b) := mul_assoc _ _ _
      _ = b := hy.symm
    have hbe : b * e = b := calc
      b * e = (b * b) * x := (mul_assoc _ _ _).symm
      _ = b := hx.symm
    have hee : e * e = e := calc
      e * e = (e * b) * x := (mul_assoc _ _ _).symm
      _ = e := congrArg (· * x) heb
    let c := e * x
    have hcy : c = y * e := calc
      c = (y * b) * x := congrArg (· * x) hey
      _ = y * e := mul_assoc _ _ _
    refine ⟨e, c, hee, heb, hbe, ?_, ?_, ?_, ?_⟩
    · calc
        e * c = (e * e) * x := (mul_assoc _ _ _).symm
        _ = c := congrArg (· * x) hee
    · calc
        c * e = (y * e) * e := congrArg (· * e) hcy
        _ = y * (e * e) := mul_assoc _ _ _
        _ = y * e := congrArg (y * ·) hee
        _ = c := hcy.symm
    · calc
        b * c = (b * e) * x := (mul_assoc _ _ _).symm
        _ = e := congrArg (· * x) hbe
    · calc
        c * b = (y * e) * b := congrArg (· * b) hcy
        _ = y * (e * b) := mul_assoc _ _ _
        _ = y * b := congrArg (y * ·) heb
        _ = e := hey.symm
  · rintro ⟨e, c, _, heb, hbe, _, _, hbc, hcb⟩
    refine ⟨c, c, ?_, ?_⟩
    · calc
        b = b * e := hbe.symm
        _ = b * (b * c) := congrArg (b * ·) hbc.symm
        _ = (b * b) * c := (mul_assoc _ _ _).symm
    · calc
        b = e * b := heb.symm
        _ = (c * b) * b := congrArg (· * b) hcb.symm
        _ = c * (b * b) := mul_assoc _ _ _

theorem OMA.solution : type_of% @OMA.S_mo_287746.main := by
  constructor
  · intro S inst a
    constructor
    · constructor
      · rintro ⟨b, hm, hr⟩
        exact ⟨b, hm, (regular_local_equiv b).mp hr⟩
      · rintro ⟨b, hm, hu⟩
        exact ⟨b, hm, (regular_local_equiv b).mpr hu⟩
    · rintro ⟨b, hm, hid⟩
      exact ⟨b, hm, b, b, by simp only [hid], by simp only [hid]⟩
  · refine ⟨ℤ, inferInstance, -1, ?_, ?_⟩
    · exact ⟨-1, by norm_num [MutualInverses], -1, -1, by norm_num, by norm_num⟩
    · rintro ⟨b, hm, hid⟩
      have h : (-1 : ℤ) * b * (-1) = -1 := hm.1
      have hb : b = -1 := by simpa using h
      subst b
      norm_num at hid
