import OMAStatements.S_mo_102700
universe u

inductive OMA.Emp : Type u

instance OMA.empIsEmpty : IsEmpty OMA.Emp.{u} := ⟨fun x => nomatch x⟩

instance OMA.empMetric : MetricSpace OMA.Emp.{u} where
  dist x _ := nomatch x
  dist_self x := nomatch x
  dist_comm x := nomatch x
  dist_triangle x := nomatch x
  eq_of_dist_eq_zero {x} := nomatch x

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_102700.main) := by
  intro h
  have hc : CompactSpace OMA.Emp := Finite.compactSpace
  obtain ⟨U, _, _, r, _⟩ := h OMA.Emp (fun p _ _ _ => nomatch p) PUnit (fun x => nomatch x)
    (Topology.IsEmbedding.of_subsingleton _)
  exact nomatch (r PUnit.unit)
