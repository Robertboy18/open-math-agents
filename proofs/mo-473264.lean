import OMAStatements.S_mo_473264

open OMA.S_mo_473264

theorem OMA.solution : type_of% @OMA.S_mo_473264.main := by
  classical
  intro μ n t j A B hA hB hcard σ hσ
  let T := actOn σ t
  have hcol (k : ℕ) (x : Fin n) (hx : x ∈ column t k) : colOf T x = k := by
    have him : x ∈ (column t k).image σ := by
      rw [hσ k]
      exact hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp him
    change colOf t (σ.symm (σ y)) = k
    rw [σ.symm_apply_apply]
    exact (Finset.mem_filter.mp hy).2
  have hcell (x : Fin n) (hx : x ∈ A ∪ B) : (rowOf T x, j) ∈ μ := by
    have hle : j ≤ colOf T x := by
      rcases Finset.mem_union.mp hx with ha | hb
      · rw [hcol j x (hA ha)]
      · rw [hcol (j + 1) x (hB hb)]
        omega
    exact μ.up_left_mem (le_refl (rowOf T x)) hle (T.symm x).property
  let f (x : Fin n) : Fin n :=
    if h : (rowOf T x, j) ∈ μ then t ⟨(rowOf T x, j), h⟩ else x
  have heq (x : Fin n) (hx : x ∈ A ∪ B) :
      f x = t ⟨(rowOf T x, j), hcell x hx⟩ := by
    simp only [f, dif_pos (hcell x hx)]
  have hmap : Set.MapsTo f (↑(A ∪ B) : Set (Fin n)) (↑(column t j)) := by
    intro x hx
    change f x ∈ column t j
    rw [heq x hx]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [colOf, cellOf, Equiv.symm_apply_apply]
  obtain ⟨a, ha, b, hb, hab, he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmap
  refine ⟨a, ha, b, hb, hab, ?_⟩
  rw [heq a ha, heq b hb] at he
  have hh := t.injective he
  have hr := congrArg (fun c : {p : ℕ × ℕ // p ∈ μ} => c.val.1) hh
  exact hr
