import OMAStatements.S_mo_127106
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.TypeTags.Basic

open OMA.S_mo_127106

lemma comm_mem_closure_aux {G : Type*} [Group G] (a b : G) (n : ℕ) :
    a * b * a⁻¹ * b⁻¹ ∈ Subgroup.normalClosure ({a * b ^ n} : Set G) := by
  let u := a * b ^ n
  let N := Subgroup.normalClosure ({u} : Set G)
  have hu : u ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton u)
  have hmem : u * (b * u⁻¹ * b⁻¹) ∈ N :=
    N.mul_mem hu (Subgroup.Normal.conj_mem (inferInstance : N.Normal) _ (N.inv_mem hu) b)
  have hid : a * b * a⁻¹ * b⁻¹ = u * (b * u⁻¹ * b⁻¹) := by
    calc
      _ = a * (b * b ^ n) * (b ^ n)⁻¹ * a⁻¹ * b⁻¹ := by simp [mul_assoc]
      _ = _ := by
        rw [← pow_mul_comm' b n]
        simp [u, mul_assoc]
  rw [hid]
  exact hmem

lemma not_conj_aux {G H : Type*} [Group G] [CommGroup H] (f : G →* H) (a b : G)
    {q : H} (ha : f a = 1) (hb : f b = q) (hne : (1 : H) ≠ q) :
    ¬ IsConj a b ∧ ¬ IsConj a b⁻¹ := by
  constructor
  · intro h
    exact hne (ha.symm.trans ((isConj_iff_eq.mp (f.map_isConj h)).trans hb))
  · intro h
    have e := isConj_iff_eq.mp (f.map_isConj h)
    rw [ha, map_inv, hb] at e
    exact hne (by simpa using congrArg Inv.inv e)

lemma comm_non_one_aux : c ≠ 1 := by
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let f : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift (fun i => if i = 0 then a else b)
  have fx : f x = a := by simp [f, x]
  have fy : f y = b := by simp [f, y]
  intro h
  have e := congrArg f h
  simp only [c, map_mul, map_inv, map_one, fx, fy] at e
  have hn : (a * b * a⁻¹ * b⁻¹) 0 ≠ 0 := by decide
  exact hn (congrArg (fun t : Equiv.Perm (Fin 3) => t 0) e)

lemma nonconj_word_aux (n : ℕ) :
    ¬ IsConj c (x * y ^ n) ∧ ¬ IsConj c (x * y ^ n)⁻¹ := by
  let f : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift (fun i => if i = 0 then Multiplicative.ofAdd (1 : ℤ) else 1)
  have fx : f x = Multiplicative.ofAdd (1 : ℤ) := by simp [f, x]
  have fy : f y = 1 := by simp [f, y]
  have fc : f c = 1 := by simp [c, fx, fy]
  have fw : f (x * y ^ n) = Multiplicative.ofAdd (1 : ℤ) := by simp [fx, fy]
  exact not_conj_aux f c (x * y ^ n) (q := Multiplicative.ofAdd (1 : ℤ)) fc fw (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_127106.main := by
  exact ⟨comm_mem_closure_aux x y 2013, comm_non_one_aux, nonconj_word_aux 2013⟩
