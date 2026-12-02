import OMAStatements.S_mo_116110

namespace OMA_mo_116110_proof

open SimpleGraph OMA.S_mo_116110

lemma indepNum_strongPower_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) (φ : α → β)
    (hφ : ∀ u v, u ≠ v → ¬ G.Adj u v → φ u ≠ φ v ∧ ¬ H.Adj (φ u) (φ v)) (k : ℕ) :
    (strongPower G k).indepNum ≤ (strongPower H k).indepNum := by
  classical
  have key : ∀ x y : Fin k → α, x ≠ y → ¬ (strongPower G k).Adj x y →
      (fun i => φ (x i)) ≠ (fun i => φ (y i)) ∧
        ¬ (strongPower H k).Adj (fun i => φ (x i)) (fun i => φ (y i)) := by
    intro x y hxy hadj
    have : ∃ i, x i ≠ y i ∧ ¬ G.Adj (x i) (y i) := by
      by_contra hcon
      apply hadj
      refine ⟨hxy, fun i => ?_⟩
      by_cases h : x i = y i
      · exact Or.inl h
      · by_contra h'
        exact hcon ⟨i, h, fun ha => h' (Or.inr ha)⟩
    obtain ⟨i, hi1, hi2⟩ := this
    obtain ⟨h1, h2⟩ := hφ _ _ hi1 hi2
    refine ⟨fun h => h1 (congrFun h i), fun h => ?_⟩
    rcases h.2 i with h' | h'
    · exact h1 h'
    · exact h2 h'
  obtain ⟨s, hs⟩ := (strongPower G k).exists_isNIndepSet_indepNum
  have hinj : Set.InjOn (fun x : Fin k → α => fun i => φ (x i)) s := by
    intro x hx y hy hxy
    by_contra hne
    exact (key x y hne (hs.isIndepSet hx hy hne)).1 hxy
  have hind : (strongPower H k).IsIndepSet
      ((s.image (fun x : Fin k → α => fun i => φ (x i)) : Finset _) : Set _) := by
    intro a ha b hb hab
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    have hxy : x ≠ y := fun h => hab (h ▸ rfl)
    exact (key x y hxy (hs.isIndepSet hx hy hxy)).2
  have := hind.card_le_indepNum
  rw [Finset.card_image_of_injOn hinj, hs.card_eq] at this
  exact this

def phi (c : Fin 5) : Option (Fin 5) → Fin 5
  | none => c
  | some i => i

lemma hub_ok (removed : Finset (Fin 5)) (c : Fin 5)
    (hc : ∀ i ∈ removed, c ≠ i ∧ ¬ (cycleGraph 5).Adj c i) :
    ∀ u v, u ≠ v → ¬ (wheel removed).Adj u v →
      phi c u ≠ phi c v ∧ ¬ (cycleGraph 5).Adj (phi c u) (phi c v) := by
  rintro (_ | i) (_ | j) huv hadj
  · exact absurd rfl huv
  · change ¬ (j ∉ removed) at hadj
    exact hc j (not_not.mp hadj)
  · change ¬ (i ∉ removed) at hadj
    obtain ⟨h1, h2⟩ := hc i (not_not.mp hadj)
    exact ⟨Ne.symm h1, fun h => h2 h.symm⟩
  · change ¬ (cycleGraph 5).Adj i j at hadj
    exact ⟨fun h => huv (congrArg some (h : i = j)), hadj⟩

lemma indepNum_eq (removed : Finset (Fin 5)) (c : Fin 5)
    (hc : ∀ i ∈ removed, c ≠ i ∧ ¬ (cycleGraph 5).Adj c i) (k : ℕ) :
    (strongPower (wheel removed) k).indepNum = (strongPower (cycleGraph 5) k).indepNum :=
  le_antisymm (indepNum_strongPower_le _ _ (phi c) (hub_ok removed c hc) k)
    (indepNum_strongPower_le _ _ some
      (fun _ _ huv hadj => ⟨fun h => huv (Option.some_injective _ h), hadj⟩) k)

lemma capacity_eq (removed : Finset (Fin 5)) (c : Fin 5)
    (hc : ∀ i ∈ removed, c ≠ i ∧ ¬ (cycleGraph 5).Adj c i) :
    shannonCapacity (wheel removed) = shannonCapacity (cycleGraph 5) := by
  unfold shannonCapacity
  simp only [indepNum_eq removed c hc]

end OMA_mo_116110_proof

theorem OMA.solution : type_of% @OMA.S_mo_116110.main :=
  ⟨OMA_mo_116110_proof.capacity_eq ∅ 0 (by decide),
    OMA_mo_116110_proof.capacity_eq {0} 2 (by decide),
    OMA_mo_116110_proof.capacity_eq {0, 1} 3 (by decide)⟩
