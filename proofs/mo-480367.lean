import OMAStatements.S_mo_480367

open OMA.S_mo_480367

lemma trivialBundleT2 {Γ : Type*} [Group Γ] [Subsingleton Γ] [TopologicalSpace Γ]
    (N : OnePoint ℕ → Subgroup Γ) [∀ k, (N k).Normal] : T2Space (Bundle N) := by
  let q : OnePoint ℕ × Γ → Bundle N := fun p => point N p.1 p.2
  have hfst : Continuous (fun x : Bundle N => x.1) := by
    apply (continuous_coinduced_dom (f := q)).2
    exact continuous_fst
  haveI : ∀ k, Subsingleton (Γ ⧸ N k) :=
    fun k => Quotient.instSubsingletonQuotient (QuotientGroup.leftRel (N k))
  exact T2Space.of_injective_continuous Sigma.fst_injective hfst

lemma badBundleSection {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (N : OnePoint ℕ → Subgroup Γ) [∀ k, (N k).Normal]
    (F : CompactlySupportedContinuousMap (Bundle N) ℂ)
    (hF : ∀ x, F x = (sectionSet N 1).indicator (fun _ => (1 : ℂ)) x) : False := by
  classical
  let q : OnePoint ℕ × Γ → Bundle N := fun p => point N p.1 p.2
  have hq : Continuous q := continuous_coinduced_rng
  let f : OnePoint ℕ → ℂ := fun k => F (point N k 1)
  have hp : Continuous (fun k : OnePoint ℕ => point N k 1) :=
    hq.comp (continuous_id.prodMk (continuous_const (y := (1 : Γ))))
  have hf : Continuous f := (map_continuous F).comp hp
  have hn (n : ℕ) : f (n : OnePoint ℕ) = 1 := by
    dsimp only [f]
    rw [hF]
    exact Set.indicator_of_mem (show point N (n : OnePoint ℕ) 1 ∈ sectionSet N 1 from ⟨n, rfl⟩) _
  have hall : ∀ k, f k = 1 :=
    isClosed_property OnePoint.denseRange_coe (isClosed_eq hf continuous_const) hn
  have hnot : point N OnePoint.infty 1 ∉ sectionSet N 1 := by
    rintro ⟨n, he⟩
    exact OnePoint.coe_ne_infty n (congrArg (fun x : Bundle N => x.1) he)
  have hz : f OnePoint.infty = 0 := by
    dsimp only [f]
    rw [hF]
    exact Set.indicator_of_notMem hnot _
  exact zero_ne_one (hz.symm.trans (hall OnePoint.infty))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480367.main) := by
  intro h
  obtain ⟨L, _, hL, _⟩ := h PUnit (fun _ => ⊥) (fun _ _ => rfl)
    (fun _ _ _ => le_rfl) (fun _ => inferInstance) (trivialBundleT2 _)
  exact badBundleSection _ (L (MonoidAlgebra.of ℂ _ 1)) (hL 1)
