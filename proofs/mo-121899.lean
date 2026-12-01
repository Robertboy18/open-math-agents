import OMAStatements.S_mo_121899
import Mathlib

open Geometry

namespace Registry121899

abbrev E := Fin 2 → ℝ

def dots (A : Set E) : SimplicialComplex ℝ E where
  faces := {s | ∃ x ∈ A, s = {x}}
  isRelLowerSet_faces := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := hs
    refine ⟨Finset.singleton_nonempty _, ?_⟩
    intro t ht hn
    obtain ⟨y, hy⟩ := hn
    have hy' : y = x := Finset.mem_singleton.mp (ht hy)
    subst y
    exact ⟨x, hx, Finset.Subset.antisymm ht (Finset.singleton_subset_iff.mpr hy)⟩
  indep := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := hs
    have : Subsingleton (↥({x} : Finset E)) := ⟨by
      intro a b
      exact Subtype.ext ((Finset.mem_singleton.mp a.property).trans
        (Finset.mem_singleton.mp b.property).symm)⟩
    exact affineIndependent_of_subsingleton _ _
  inter_subset_convexHull := by
    intro s t hs ht
    obtain ⟨x, hx, rfl⟩ := hs
    obtain ⟨y, hy, rfl⟩ := ht
    simp only [Finset.coe_singleton, convexHull_singleton]
    exact subset_convexHull _ _

lemma dots_space (A : Set E) : (dots A).space ⊆ A := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨y, hy, rfl⟩ := hs
  have he : x = y := by simpa using hxs
  exact he ▸ hy

lemma vert_in_face {K : SimplicialComplex ℝ E} {s : Finset E} {p : E}
    (hs : s ∈ K.faces) (hp : {p} ∈ K.faces)
    (hps : p ∈ convexHull ℝ (s : Set E)) : p ∈ s := by
  classical
  by_contra hn
  have hsing : p ∈ convexHull ℝ (({p} : Finset E) : Set E) := by simp
  have h := K.inter_subset_convexHull hs hp ⟨hps, hsing⟩
  have he : (s : Set E) ∩ (({p} : Finset E) : Set E) = ∅ := by
    ext x
    simp only [Finset.coe_singleton, Set.mem_inter_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hx he
    exact hn (he ▸ hx)
  rw [he] at h
  simpa using h

end Registry121899

open Registry121899

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_121899.main) := by
  classical
  intro claim
  let b := Pi.basisFun ℝ (Fin 2)
  let S : Finset E := (Set.finite_range (b : Fin 2 → E)).toFinset
  have hS : (S : Set E) = Set.range b := Set.Finite.coe_toFinset _
  have hind : AffineIndependent ℝ ((↑) : S → E) := by
    change AffineIndependent ℝ (Subtype.val : ↥(S : Set E) → E)
    rw [hS]
    exact b.linearIndependent.affineIndependent.range
  let C := convexHull ℝ (S : Set E)
  have hb (i : Fin 2) : b i ∈ C := by
    apply subset_convexHull
    rw [hS]
    exact Set.mem_range_self _
  have hinf : C.Infinite :=
    (convex_convexHull ℝ (S : Set E)).isPreconnected.infinite_of_nontrivial
      ⟨b 0, hb 0, b 1, hb 1, b.injective.ne (by decide)⟩
  have hex : ∃ q ∈ C, q ∉ S := by
    by_contra! h
    exact hinf (S.finite_toSet.subset h)
  obtain ⟨q, hq, hqS⟩ := hex
  let A : Set E := C \ {q}
  obtain ⟨K, hsub, hspace, hvert⟩ := claim 2 (dots A) S hind
    (fun x hx => (dots_space A hx).1)
  have hqK : q ∈ K.space := hspace.symm ▸ hq
  obtain ⟨s, hs, hqs⟩ := SimplicialComplex.mem_space_iff.mp hqK
  let D := convexHull ℝ (s : Set E)
  have hDC : D ⊆ C := by
    intro x hx
    change x ∈ convexHull ℝ (S : Set E)
    rw [← hspace]
    exact SimplicialComplex.mem_space_iff.mpr ⟨s, hs, hx⟩
  have hfin : D.Finite := by
    apply (s.finite_toSet.insert q).subset
    intro x hx
    by_cases he : x = q
    · exact Or.inl he
    · apply Set.mem_insert_of_mem
      have hv : {x} ∈ (dots A).faces := ⟨x, ⟨hDC hx, he⟩, rfl⟩
      exact vert_in_face hs (hsub hv) hx
  have hsingle : D.Subsingleton := Set.not_nontrivial_iff.mp fun hn =>
    (convex_convexHull ℝ (s : Set E)).isPreconnected.infinite_of_nontrivial hn hfin
  obtain ⟨v, hv⟩ := SimplicialComplex.nonempty_of_mem_faces hs
  have hvq : v = q := hsingle (subset_convexHull ℝ _ hv) hqs
  subst v
  have hqv : q ∈ K.vertices := SimplicialComplex.down_closed hs
    (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty q)
  rcases hvert hqv with hd | hS'
  · change ∃ x ∈ A, ({q} : Finset E) = {x} at hd
    obtain ⟨x, hx, he⟩ := hd
    have he' : q = x := by simpa using he
    exact hx.2 he'.symm
  · exact hqS hS'
