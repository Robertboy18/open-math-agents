import OMAStatements.S_mo_20135

namespace OMA.Mo20135

open SimpleGraph

lemma cycle_length_le_card {V : Type} {G : SimpleGraph V} {a : V} {w : G.Walk a a}
    (hw : w.IsCycle) (s : Finset V) (hs : ∀ x ∈ w.support, x ∈ s) : w.length ≤ s.card := by
  classical
  have hnd := hw.support_nodup
  have hlen : w.support.tail.length = w.length := by
    rw [List.length_tail, w.length_support]; simp
  rw [← hlen, ← List.toFinset_card_of_nodup hnd]
  apply Finset.card_le_card
  intro x hx
  rw [List.mem_toFinset] at hx
  exact hs x (List.mem_of_mem_tail hx)

lemma card_tail_le {V : Type} {G : SimpleGraph V} {a : V} (w : G.Walk a a) [DecidableEq V] :
    w.support.tail.toFinset.card ≤ w.length := by
  have := List.toFinset_card_le w.support.tail
  rw [List.length_tail, w.length_support] at this
  simpa using this

end OMA.Mo20135

open SimpleGraph
theorem OMA.solution : type_of% @OMA.S_mo_20135.main := by
  intro V G g
  constructor
  · intro hg s hs a c hc
    have hc' : (c.map (Embedding.induce (G := G) (s : Set V)).toHom).IsCycle :=
      hc.map (Embedding.induce (G := G) (s : Set V)).injective
    have h1 := (SimpleGraph.le_egirth.mp hg) _ _ hc'
    have h2 := OMA.Mo20135.cycle_length_le_card hc' s (by
      intro x hx
      rw [Walk.support_map] at hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact y.2)
    rw [Walk.length_map] at h1 h2
    have : (g : ℕ∞) ≤ (s.card : ℕ∞) := h1.trans (by exact_mod_cast h2)
    have : g ≤ s.card := by exact_mod_cast this
    omega
  · intro h
    rw [SimpleGraph.le_egirth]
    intro a w hw
    classical
    by_contra hlt
    rw [not_le] at hlt
    have hlt' : w.length < g := by exact_mod_cast hlt
    set s : Finset V := w.support.tail.toFinset with hsdef
    have hmem : ∀ x ∈ w.support, x ∈ (s : Set V) := by
      intro x hx
      rw [Finset.mem_coe, hsdef, List.mem_toFinset]
      rw [← w.cons_tail_support] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Walk.end_mem_tail_support hw.not_nil
      · exact hx
    have hcard : s.card < g := lt_of_le_of_lt (OMA.Mo20135.card_tail_le w) hlt'
    have hind : (w.induce (s : Set V) hmem).IsCycle := by
      apply Walk.IsCycle.of_map (f := (Embedding.induce (G := G) (s : Set V)).toHom)
      rw [Walk.map_induce]
      exact hw
    exact h s hcard _ hind
