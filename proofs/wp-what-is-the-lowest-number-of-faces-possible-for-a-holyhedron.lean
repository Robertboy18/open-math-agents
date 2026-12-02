import OMAStatements.S_wp_what_is_the_lowest_number_of_faces_possible_for_a_holyhedron

open OMA.S_wp_what_is_the_lowest_number_of_faces_possible_for_a_holyhedron

/-- The precedence bug `j + 1 % n ≠ i` makes the chain condition unsatisfiable:
edges `0` and `n - 1` share the vertex `v 0` but are required to be disjoint. -/
theorem OMA.holy_noChain (n : ℕ) (v : ℕ -> E) : ¬ isSimpleClosedChain n v := by
  rintro ⟨h3, -, h⟩
  have h0 := h 0 (n - 1) (by simp only [Finset.mem_range]; omega)
    (by simp only [Finset.mem_range]; omega) (by omega)
    (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have e : (n - 1 + 1) % n = 0 := by
    rw [Nat.sub_add_cancel (by omega)]; exact Nat.mod_self n
  rw [e] at h0
  exact Set.disjoint_left.mp h0 (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)

theorem OMA.holy_noFace (f : Face) : False := by
  obtain ⟨c, -, -, n, v, -, hc, -⟩ := f.hasHole
  exact OMA.holy_noChain n v hc

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_what_is_the_lowest_number_of_faces_possible_for_a_holyhedron.main) := by
  rintro ⟨k, ⟨-, P, -⟩, -⟩
  obtain ⟨K, -, hcomp, hint, -, hfr⟩ := P.body
  have hfr0 : frontier K = ∅ := by
    rw [hfr]
    ext x
    simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
    rintro ⟨f, -, -⟩
    exact OMA.holy_noFace f
  have hne : K.Nonempty := hint.mono interior_subset
  have huniv : K = Set.univ := by
    rcases frontier_eq_empty_iff.mp hfr0 with h | h
    · exact absurd h hne.ne_empty
    · exact h
  rw [huniv] at hcomp
  exact noncompact_univ E hcomp
