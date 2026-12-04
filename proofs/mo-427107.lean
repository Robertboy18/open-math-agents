import OMAStatements.S_mo_427107
import Mathlib.Tactic.Ring

open OMA.S_mo_427107

lemma delta_product_off {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {a b i j : V} (hab : G.Adj a b) (hij : ¬ G.Adj i j) :
    vertexDelta a i * vertexDelta b j = 0 := by
  by_cases hi : i = a
  · subst i
    have hj : j ≠ b := by
      rintro rfl
      exact hij hab
    simp [vertexDelta, hj]
  · simp [vertexDelta, hi]

lemma signed_edge_off {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {a b i j : V} (hab : G.Adj a b) (hij : ¬ G.Adj i j) :
    signedEdge a b i j = 0 := by
  simp only [signedEdge, delta_product_off hab hij, delta_product_off hab.symm hij, sub_self]

lemma delta_row_sum {V : Type} [Fintype V] [DecidableEq V] (a : V) :
    ∑ j, vertexDelta a j = 1 := by
  simp [vertexDelta]

lemma signed_edge_row_sum {V : Type} [Fintype V] [DecidableEq V] (a b i : V) :
    ∑ j, signedEdge a b i j = vertexDelta a i - vertexDelta b i := by
  simp only [signedEdge, Finset.sum_sub_distrib, ← Finset.mul_sum, delta_row_sum, mul_one]

lemma triangle_span_in_cycles {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    triangleSpan G ≤ cycles G := by
  apply Submodule.span_le.mpr
  rintro z ⟨a, b, c, hab, hbc, hca, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    simp [triangleBoundary, signed_edge_off hab hij, signed_edge_off hbc hij,
      signed_edge_off hca hij]
  · intro i j
    unfold triangleBoundary signedEdge
    ring
  · intro i
    simp only [triangleBoundary, Finset.sum_add_distrib, signed_edge_row_sum]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_427107.main := by
  intro V instF instD G
  rw [cliqueH1, Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
  exact ⟨fun h => h.ge, fun h => le_antisymm (triangle_span_in_cycles G) h⟩
