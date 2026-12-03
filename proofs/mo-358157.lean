import OMAStatements.S_mo_358157

open Set in
-- Adapted from openai/math lean/OAI/NumberTheory/DukePrimeDegree/Dynamics/OrbitMeasureTransfer.lean (Apache-2.0)
theorem OMA.mo358157_measurableEmbedding
    {α β : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [SigmaCompactSpace α] [TopologicalSpace β] [T2Space β]
    [MeasurableSpace β] [BorelSpace β] (f : α → β)
    (hf : Continuous f) (hinj : Function.Injective f) : MeasurableEmbedding f := by
  refine ⟨hinj, hf.measurable, ?_⟩
  intro s hs
  have hcover : f '' s = ⋃ k : ℕ, f '' (s ∩ compactCovering α k) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨k, hk⟩ := exists_mem_compactCovering x
      exact mem_iUnion.mpr ⟨k, x, ⟨hx, hk⟩, rfl⟩
    · intro hy
      obtain ⟨k, x, hx, hxy⟩ := mem_iUnion.mp hy
      exact ⟨x, hx.1, hxy⟩
  rw [hcover]
  apply MeasurableSet.iUnion
  intro k
  let C := compactCovering α k
  let : CompactSpace C := (isCompact_iff_compactSpace.mp (isCompact_compactCovering α k))
  let fc : C → β := fun x => f x.val
  have hfc : Topology.IsClosedEmbedding fc :=
    (hf.comp continuous_subtype_val).isClosedEmbedding (hinj.comp Subtype.val_injective)
  have he : f '' (s ∩ C) = fc '' ((↑) ⁻¹' s : Set C) := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨⟨x, hx.2⟩, hx.1, hxy⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x.val, ⟨hx, x.property⟩, hxy⟩
  rw [he]
  exact hfc.measurableEmbedding.measurableSet_image' (measurable_subtype_coe hs)

theorem OMA.solution : type_of% @OMA.S_mo_358157.main := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ i hi hinj
  have h := OMA.mo358157_measurableEmbedding i hi hinj
  exact ⟨h, h.equivRange, fun x => by rw [h.equivRange_apply]⟩
