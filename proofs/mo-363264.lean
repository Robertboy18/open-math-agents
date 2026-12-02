import OMAStatements.S_mo_363264

open OMA.S_mo_363264

theorem OMA.aux363264_punit (κ : Cardinal.{0}) : distributive PUnit.{1} κ := by
  intro I _ D hD p
  refine ⟨p, le_rfl, Set.mem_iInter.2 fun i => ?_⟩
  obtain ⟨q, _, hq⟩ := (hD i).1 p
  exact (Subsingleton.elim q p) ▸ hq

theorem OMA.aux363264_two (Q : Type) [PartialOrder Q] :
    distributive Q (Order.succ (Cardinal.mk PUnit.{1})) := by
  intro I hI D hD p
  have h1 : Cardinal.mk I ≤ 1 := by
    rw [Cardinal.mk_punit] at hI
    exact Order.lt_succ_iff.mp hI
  have hs : Subsingleton I := Cardinal.le_one_iff_subsingleton.mp h1
  rcases isEmpty_or_nonempty I with hE | ⟨⟨i⟩⟩
  · exact ⟨p, le_rfl, Set.mem_iInter.2 fun i => isEmptyElim i⟩
  · obtain ⟨q, hq, hqD⟩ := (hD i).1 p
    exact ⟨q, hq, Set.mem_iInter.2 fun j => Subsingleton.elim i j ▸ hqD⟩

theorem OMA.aux363264_prod (Q : ℕ → Type) [∀ n, PartialOrder (Q n)] [∀ n, Nonempty (Q n)]
    (φ : Q 1 → ℕ) (hφ : ∀ a b, a ≤ b → φ b ≤ φ a) (hφ2 : ∀ a i, ∃ b ≤ a, i ≤ φ b)
    (κ : Cardinal.{0}) (hκ : Cardinal.aleph0 < κ) :
    ¬ distributive ((n : ℕ) → Q n) κ := by
  intro h
  have key := h ℕ (by rw [Cardinal.mk_nat]; exact hκ) (fun i => {f | i ≤ φ (f 1)})
    (fun i => ⟨fun f => ?_, fun f g hgf hf => le_trans hf (hφ _ _ (hgf 1))⟩)
    (fun n => Classical.arbitrary _)
  · obtain ⟨q, _, hq⟩ := key
    have h2 := Set.mem_iInter.1 hq (φ (q 1) + 1)
    change φ (q 1) + 1 ≤ φ (q 1) at h2
    omega
  · obtain ⟨b, hb, hib⟩ := hφ2 (f 1) i
    refine ⟨Function.update f 1 b, ?_, ?_⟩
    · intro n
      by_cases hn : n = 1
      · subst hn
        simpa using hb
      · simp [Function.update_of_ne hn]
    · change i ≤ φ (Function.update f 1 b 1)
      simpa using hib

def OMA.fam363264 : ℕ → PartOrd.{0}
  | 0 => PartOrd.of ℝ
  | 1 => PartOrd.of PUnit.{1}
  | 2 => PartOrd.of ℕᵒᵈ
  | (_ + 3) => PartOrd.of PUnit.{1}

instance OMA.fam363264_ne (n : ℕ) : Nonempty (OMA.fam363264 (n + 1)) := by
  rcases n with _ | _ | n
  · exact ⟨PUnit.unit⟩
  · exact ⟨(OrderDual.toDual (0 : ℕ) : ℕᵒᵈ)⟩
  · exact ⟨PUnit.unit⟩

theorem OMA.solution : type_of% @OMA.S_mo_363264.main := by
  intro h
  refine OMA.aux363264_prod (fun n => OMA.fam363264 (n + 1))
    (fun a => OrderDual.ofDual (show ℕᵒᵈ from a)) ?_ ?_ (Cardinal.mk (OMA.fam363264 0)) ?_
    (h OMA.fam363264 ?_)
  · intro a b hab
    exact hab
  · intro a i
    exact ⟨(OrderDual.toDual (max i (OrderDual.ofDual (show ℕᵒᵈ from a)) : ℕ) : ℕᵒᵈ), Nat.le_max_right _ _,
      Nat.le_max_left _ _⟩
  · change Cardinal.aleph0 < Cardinal.mk ℝ
    rw [Cardinal.mk_real]
    exact Cardinal.aleph0_lt_continuum
  · intro n
    rcases n with _ | _ | n
    · exact OMA.aux363264_punit _
    · exact OMA.aux363264_two _
    · exact OMA.aux363264_punit _
