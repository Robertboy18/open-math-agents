import OMAStatements.S_mo_383550

open OMA.S_mo_383550

lemma componentExponentBound {a b c d : ℕ} (ha : a ≤ d) (hb : b ≤ d)
    (hca : c < a) (hcb : c < b) :
    (2 : ℕ) ^ (d - a) + 2 ^ (d - b) ≤ 2 ^ (d - c) := by
  have h₁ : (2 : ℕ) ^ (d - a) ≤ 2 ^ (d - c - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : (2 : ℕ) ^ (d - b) ≤ 2 ^ (d - c - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (2 : ℕ) ^ (d - c - 1) + 2 ^ (d - c - 1) := Nat.add_le_add h₁ h₂
    _ = 2 ^ ((d - c - 1) + 1) := by rw [pow_succ]; omega
    _ = 2 ^ (d - c) := by rw [show d - c - 1 + 1 = d - c by omega]

theorem OMA.solution : type_of% @OMA.S_mo_383550.main := by
  intro V inst g d D hD X hex
  induction hex with
  | @input X hd hsum =>
    intro C hC
    refine ⟨(g.dim_mono (g.component_le hC)).trans hd, ?_⟩
    calc
      g.degree C ≤ ∑ i ∈ g.components X, g.degree i :=
        Finset.single_le_sum (fun i _ => Nat.zero_le (g.degree i)) hC
      _ ≤ D := hsum
      _ = D ^ (1 : ℕ) := by simp
      _ ≤ D ^ ((2 : ℕ) ^ (d - g.dim C)) :=
        Nat.pow_le_pow_right hD (show 0 < (2 : ℕ) ^ (d - g.dim C) by positivity)
  | @bracket X A hX hA ih =>
    intro C hC
    have he : A = C := g.maximal hC (g.component_irred hA) (g.component_le hC) le_rfl
    subst C
    exact ih A hA
  | @inter X Y hX hY ihX ihY =>
    intro C hC
    have hc := g.component_irred hC
    have hle : C ≤ X ⊓ Y := g.component_le hC
    obtain ⟨A, hA, hCA⟩ := g.cover hc (hle.trans inf_le_left)
    obtain ⟨B, hB, hCB⟩ := g.cover hc (hle.trans inf_le_right)
    have bdA := ihX A hA
    have bdB := ihY B hB
    by_cases ea : C = A
    · simpa only [ea] using bdA
    by_cases eb : C = B
    · simpa only [eb] using bdB
    have ha := g.component_irred hA
    have hb := g.component_irred hB
    have hda := g.dim_strict hc ha (lt_of_le_of_ne hCA ea)
    have hdb := g.dim_strict hc hb (lt_of_le_of_ne hCB eb)
    obtain ⟨T, hT, hCT⟩ := g.cover hc (le_inf hCA hCB)
    have hle' : A ⊓ B ≤ X ⊓ Y := inf_le_inf (g.component_le hA) (g.component_le hB)
    have he : T = C :=
      g.maximal hC (g.component_irred hT) hCT ((g.component_le hT).trans hle')
    subst T
    refine ⟨hda.le.trans bdA.1, ?_⟩
    calc
      g.degree C ≤ g.degree A * g.degree B := g.bezout ha hb hT
      _ ≤ D ^ ((2 : ℕ) ^ (d - g.dim A)) * D ^ ((2 : ℕ) ^ (d - g.dim B)) :=
        Nat.mul_le_mul bdA.2 bdB.2
      _ = D ^ ((2 : ℕ) ^ (d - g.dim A) + 2 ^ (d - g.dim B)) := (pow_add ..).symm
      _ ≤ D ^ ((2 : ℕ) ^ (d - g.dim C)) :=
        Nat.pow_le_pow_right hD (componentExponentBound bdA.1 bdB.1 hda hdb)
