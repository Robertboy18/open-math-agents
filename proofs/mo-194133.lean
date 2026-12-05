import OMAStatements.S_mo_194133

open OMA.S_mo_194133 in
theorem OMA.aux_mem_trace {X : Type} (S : Set X) (P : Set (Set X)) (A : Set X) :
    A ∈ trace S P ↔ (∃ R ∈ P, A = S ∩ R) ∧ A ≠ ∅ := Iff.rfl

open OMA.S_mo_194133 in
theorem OMA.aux_mem_meet {X : Type} (P Q : Set (Set X)) (A : Set X) :
    A ∈ meet P Q ↔ (∃ R ∈ P, ∃ S ∈ Q, A = R ∩ S) ∧ A ≠ ∅ := Iff.rfl

open OMA.S_mo_194133 in
theorem OMA.aux_sub {X : Type} {S T : Set X} {P Q : Set (Set X)} (hTS : T ⊆ S)
    (h : trace S P = trace S Q) : trace T P ⊆ trace T Q := by
  intro A hA
  rw [OMA.aux_mem_trace] at hA ⊢
  obtain ⟨⟨R, hR, rfl⟩, hne⟩ := hA
  obtain ⟨x, hxT, hxR⟩ := Set.nonempty_iff_ne_empty.2 hne
  have h1 : S ∩ R ∈ trace S P := by
    rw [OMA.aux_mem_trace]
    exact ⟨⟨R, hR, rfl⟩, Set.nonempty_iff_ne_empty.1 ⟨x, hTS hxT, hxR⟩⟩
  rw [h, OMA.aux_mem_trace] at h1
  obtain ⟨⟨R', hR', e⟩, -⟩ := h1
  refine ⟨⟨R', hR', ?_⟩, hne⟩
  ext y
  constructor
  · rintro ⟨hyT, hyR⟩
    have : y ∈ S ∩ R' := e ▸ (⟨hTS hyT, hyR⟩ : y ∈ S ∩ R)
    exact ⟨hyT, this.2⟩
  · rintro ⟨hyT, hyR⟩
    have : y ∈ S ∩ R := e.symm ▸ (⟨hTS hyT, hyR⟩ : y ∈ S ∩ R')
    exact ⟨hyT, this.2⟩

open OMA.S_mo_194133 in
theorem OMA.aux_eq {X : Type} {S T : Set X} {P Q : Set (Set X)} (hTS : T ⊆ S)
    (h : trace S P = trace S Q) : trace T P = trace T Q :=
  Set.Subset.antisymm (OMA.aux_sub hTS h) (OMA.aux_sub hTS h.symm)

open OMA.S_mo_194133 in
theorem OMA.aux_meet_sub {X : Type} {T : Set X} {P Q P' Q' : Set (Set X)}
    (h : trace T P = trace T Q) (h' : trace T P' = trace T Q') :
    trace T (meet P P') ⊆ trace T (meet Q Q') := by
  intro A hA
  rw [OMA.aux_mem_trace] at hA ⊢
  obtain ⟨⟨B, hB, rfl⟩, hne⟩ := hA
  rw [OMA.aux_mem_meet] at hB
  obtain ⟨⟨R, hR, R', hR', rfl⟩, -⟩ := hB
  obtain ⟨x, hxT, hxR, hxR'⟩ := Set.nonempty_iff_ne_empty.2 hne
  have h1 : T ∩ R ∈ trace T P := by
    rw [OMA.aux_mem_trace]
    exact ⟨⟨R, hR, rfl⟩, Set.nonempty_iff_ne_empty.1 ⟨x, hxT, hxR⟩⟩
  have h2 : T ∩ R' ∈ trace T P' := by
    rw [OMA.aux_mem_trace]
    exact ⟨⟨R', hR', rfl⟩, Set.nonempty_iff_ne_empty.1 ⟨x, hxT, hxR'⟩⟩
  rw [h, OMA.aux_mem_trace] at h1
  rw [h', OMA.aux_mem_trace] at h2
  obtain ⟨⟨R1, hR1, e1⟩, -⟩ := h1
  obtain ⟨⟨R1', hR1', e2⟩, -⟩ := h2
  have hx1 : x ∈ T ∩ R1 := e1 ▸ (⟨hxT, hxR⟩ : x ∈ T ∩ R)
  have hx2 : x ∈ T ∩ R1' := e2 ▸ (⟨hxT, hxR'⟩ : x ∈ T ∩ R')
  refine ⟨⟨R1 ∩ R1', ?_, ?_⟩, hne⟩
  · rw [OMA.aux_mem_meet]
    exact ⟨⟨R1, hR1, R1', hR1', rfl⟩, Set.nonempty_iff_ne_empty.1 ⟨x, hx1.2, hx2.2⟩⟩
  · ext y
    constructor
    · rintro ⟨hyT, hyR, hyR'⟩
      have a : y ∈ T ∩ R1 := e1 ▸ (⟨hyT, hyR⟩ : y ∈ T ∩ R)
      have b : y ∈ T ∩ R1' := e2 ▸ (⟨hyT, hyR'⟩ : y ∈ T ∩ R')
      exact ⟨hyT, a.2, b.2⟩
    · rintro ⟨hyT, hyR, hyR'⟩
      have a : y ∈ T ∩ R := e1.symm ▸ (⟨hyT, hyR⟩ : y ∈ T ∩ R1)
      have b : y ∈ T ∩ R' := e2.symm ▸ (⟨hyT, hyR'⟩ : y ∈ T ∩ R1')
      exact ⟨hyT, a.2, b.2⟩

open OMA.S_mo_194133 in
theorem OMA.solution : type_of% @OMA.S_mo_194133.main := by
  intro X Z
  refine ⟨fun P _ => ⟨Set.univ, Filter.univ_mem, rfl⟩, ?_, ?_, ?_⟩
  · rintro P Q _ _ ⟨S, hS, h⟩
    exact ⟨S, hS, h.symm⟩
  · rintro P Q R _ _ _ ⟨S, hS, h⟩ ⟨S', hS', h'⟩
    exact ⟨S ∩ S', Filter.inter_mem hS hS',
      (OMA.aux_eq Set.inter_subset_left h).trans (OMA.aux_eq Set.inter_subset_right h')⟩
  · rintro P Q P' Q' _ _ _ _ ⟨S, hS, h⟩ ⟨S', hS', h'⟩
    have e1 := OMA.aux_eq (T := S ∩ S') Set.inter_subset_left h
    have e2 := OMA.aux_eq (T := S ∩ S') Set.inter_subset_right h'
    exact ⟨S ∩ S', Filter.inter_mem hS hS',
      Set.Subset.antisymm (OMA.aux_meet_sub e1 e2) (OMA.aux_meet_sub e1.symm e2.symm)⟩
