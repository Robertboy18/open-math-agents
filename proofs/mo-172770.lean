import OMAStatements.S_mo_172770

open SimpleGraph
open OMA.S_mo_172770

namespace PackingProof

variable {V : Type*} {G : SimpleGraph V} {s t : V} {ι : Type*}

lemma full_same {p q : G.Path s t} (h : NonAdjacent pathVertices p q) : p = q := by
  by_cases he : s = t
  · subst t
    exact Subtype.ext ((Walk.isPath_iff_eq_nil.mp p.2).trans (Walk.isPath_iff_eq_nil.mp q.2).symm)
  · exact False.elim (h (show s ∈ pathVertices p from p.val.start_mem_support)
      (show q.val.snd ∈ pathVertices q from q.val.getVert_mem_support 1)
      (Walk.adj_snd (Walk.not_nil_of_ne he)))

lemma full_iff : HasPacking (G := G) (s := s) (t := t) pathVertices ι ↔
    Subsingleton ι ∧ (Nonempty ι → G.Reachable s t) := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨⟨fun i j => ?_⟩, fun ⟨i⟩ => ⟨(f i).val⟩⟩
    by_contra hij
    exact hij (f.injective (full_same (hf hij)))
  · rintro ⟨hs, hr⟩
    have ex (i : ι) : Nonempty (G.Path s t) := by
      obtain ⟨w, hw⟩ := (hr ⟨i⟩).exists_isPath
      exact ⟨⟨w,hw⟩⟩
    exact ⟨⟨fun i => Classical.choice (ex i), fun {i j} _ => hs.elim i j⟩,
      fun i j h => (h (hs.elim i j)).elim⟩

lemma nonadj_swap {F : G.Path s t → Set V} {p q : G.Path s t}
    (h : NonAdjacent F p q) : NonAdjacent F q p :=
  fun _ _ ha hb e => h hb ha e.symm

lemma internal_at (p : G.Path s t) {k : ℕ} (hk : 0 < k) (hk' : k < p.val.length) :
    p.val.getVert k ∈ internalVertices p :=
  ⟨p.val.getVert_mem_support k,
    fun h => (Nat.ne_of_gt hk) ((p.2.getVert_eq_start_iff hk'.le).mp h),
    fun h => hk'.ne ((p.2.getVert_eq_end_iff hk'.le).mp h)⟩

lemma short_of_shared {p q : G.Path s t} {a : V} (hp : a ∈ internalVertices p)
    (hq : a ∈ internalVertices q) (h : NonAdjacent internalVertices p q) :
    p.val.length = 2 ∧ p.val.getVert 1 = a := by
  obtain ⟨k, hka, hkl⟩ := Walk.mem_support_iff_exists_getVert.mp hp.1
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hp.2.1 (hka.symm.trans p.val.getVert_zero)
  have hkend : k ≠ p.val.length := by
    intro he
    rw [he, p.val.getVert_length] at hka
    exact hp.2.2 hka.symm
  have hk : k = 1 := by
    by_contra hn
    have hi := internal_at p (k := k - 1) (by omega) (by omega)
    apply h hi hq
    have he := p.val.adj_getVert_succ (i := k - 1) (by omega)
    rwa [show k - 1 + 1 = k by omega, hka] at he
  have hl : p.val.length = k + 1 := by
    by_contra hn
    have hi := internal_at p (k := k + 1) (by omega) (by omega)
    apply h hi hq
    have he := p.val.adj_getVert_succ (i := k) (by omega)
    rw [hka] at he
    exact he.symm
  exact ⟨by omega, hk ▸ hka⟩

lemma interiors_disjoint {p q : G.Path s t} (hne : p ≠ q) (h : NonAdjacent internalVertices p q) :
    Disjoint (internalVertices p) (internalVertices q) := by
  apply Set.disjoint_left.mpr
  intro a hp hq
  obtain ⟨lp, ep⟩ := short_of_shared hp hq h
  obtain ⟨lq, eq⟩ := short_of_shared hq hp (nonadj_swap h)
  apply hne
  apply Subtype.ext
  apply Walk.ext_getVert_le_length (lp.trans lq.symm)
  intro k hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · simp
  · exact ep.trans eq.symm
  · exact ((lp ▸ p.val.getVert_length) : p.val.getVert 2 = t) |>.trans
      (((lq ▸ q.val.getVert_length) : q.val.getVert 2 = t)).symm

lemma indep_range (f : ι ↪ V) : G.IsIndepSet (Set.range f) ↔
    Pairwise (fun i j => ¬G.Adj (f i) (f j)) := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h i j hij
    exact h ⟨i,rfl⟩ ⟨j,rfl⟩ (fun he => hij (f.injective he))
  · rintro h _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne
    exact h (fun he => hne (congrArg f he))

lemma conflict_iff {F : G.Path s t → Set V} : HasPacking F ι ↔ HasIndependentSet (conflictGraph F) ι := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, (indep_range f).2 ?_⟩
    intro i j hij e
    rcases (SimpleGraph.fromRel_adj _ _ _).mp e with ⟨_, hh | hh⟩
    · exact hh (hf hij)
    · exact hh (hf hij.symm)
  · rintro ⟨f, hf⟩
    refine ⟨f, ?_⟩
    intro i j hij
    by_contra hh
    apply (indep_range f).1 hf hij
    exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun he => hij (f.injective he), Or.inl hh⟩

lemma left_adj {x y : V} : (terminalExtension G).Adj (.inl x) (.inl y) ↔ G.Adj x y := by
  rw [terminalExtension, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact (show G.Adj y x from h).symm
  · intro h
    exact ⟨fun he => h.ne (Sum.inl.inj he), Or.inl h⟩

def shortPath (G : SimpleGraph V) (x : V) :
    (terminalExtension G).Path (.inr false) (.inr true) :=
  ⟨Walk.cons (v := Sum.inl x) (by simp [terminalExtension, SimpleGraph.fromRel_adj])
    (Walk.cons (by simp [terminalExtension, SimpleGraph.fromRel_adj]) Walk.nil),
    by
      apply Walk.IsPath.mk'
      change ([Sum.inr false, Sum.inl x, Sum.inr true] : List (V ⊕ Bool)).Nodup
      simp⟩

lemma short_mem (x : V) (a : V ⊕ Bool) :
    a ∈ internalVertices (shortPath G x) ↔ a = Sum.inl x := by
  change (a ∈ [Sum.inr false, Sum.inl x, Sum.inr true] ∧
    a ≠ Sum.inr false ∧ a ≠ Sum.inr true) ↔ _
  cases a with
  | inl y => simp
  | inr b => cases b <;> simp

lemma has_left (p : (terminalExtension G).Path (.inr false) (.inr true)) :
    ∃ x : V, Sum.inl x ∈ internalVertices p := by
  have he := p.val.adj_snd (Walk.not_nil_of_ne (by simp))
  have hm := p.val.getVert_mem_support 1
  change p.val.snd ∈ p.val.support at hm
  cases hx : p.val.snd with
  | inl x =>
    exact ⟨x, hx ▸ hm, by simp, by simp⟩
  | inr b =>
    rw [hx] at he
    simp [terminalExtension, SimpleGraph.fromRel_adj] at he

lemma terminal_iff : HasIndependentSet G ι ↔
    HasPacking (G := terminalExtension G) (s := Sum.inr false) (t := Sum.inr true)
      internalVertices ι := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    let g : ι ↪ (terminalExtension G).Path (.inr false) (.inr true) :=
      ⟨fun i => shortPath G (f i), by
        intro i j he
        have hm := (short_mem (G := G) (f i) (.inl (f i))).2 rfl
        change shortPath G (f i) = shortPath G (f j) at he
        rw [he] at hm
        exact f.injective (Sum.inl.inj ((short_mem _ _).1 hm))⟩
    refine ⟨g, ?_⟩
    intro i j hij a b ha hb e
    obtain rfl := (short_mem (G := G) (f i) a).1 ha
    obtain rfl := (short_mem (G := G) (f j) b).1 hb
    exact (indep_range f).1 hf hij (left_adj.mp e)
  · rintro ⟨f, hf⟩
    choose x hx using fun i => has_left (f i)
    let g : ι ↪ V := ⟨x, by
      intro i j he
      by_contra hij
      exact Set.disjoint_left.mp (interiors_disjoint (fun e => hij (f.injective e)) (hf hij))
        (hx i) (he.symm ▸ hx j)⟩
    refine ⟨g, (indep_range g).2 ?_⟩
    intro i j hij e
    exact hf hij (hx i) (hx j) (left_adj.mpr e)

end PackingProof

theorem OMA.solution : type_of% @OMA.S_mo_172770.main := by
  exact ⟨fun _ _ _ _ _ => PackingProof.full_iff,
    fun _ _ _ _ => ⟨fun _ _ => PackingProof.interiors_disjoint, fun _ => PackingProof.conflict_iff⟩,
    fun _ _ _ => PackingProof.terminal_iff⟩
