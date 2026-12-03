import OMAStatements.S_arxiv_2308_16306

open OMA.S_arxiv_2308_16306

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_16306.main := by
  intro ι _ B p m hB hpp hmm
  rcases hB with ⟨hs, hpos, hoff⟩
  have hd : B p p + B p m + B m p + B m m = B p p := by
    linarith [hs m p]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        change B p j + B m j = B j p + B j m
        rw [hs p j, hs m j]
    | some i =>
      cases j with
      | none =>
        change B i p + B i m = B p i + B m i
        rw [hs i p, hs i m]
      | some j => exact hs i j
  · intro i
    cases i with
    | none => simpa only [contracted, hd] using hpos p
    | some i => exact hpos i
  · intro i j hne
    cases i with
    | none =>
      cases j with
      | none => exact (hne rfl).elim
      | some j =>
        obtain ⟨a, ha⟩ := hoff p j (Ne.symm j.property.1)
        obtain ⟨b, hb⟩ := hoff m j (Ne.symm j.property.2)
        refine ⟨a + b, ?_⟩
        change 2 * (B p j + B m j) =
          -((a + b : ℕ) : ℤ) * (B p p + B p m + B m p + B m m)
        rw [hd, Nat.cast_add, mul_add, ha, hb, hmm] <;> ring
    | some i =>
      cases j with
      | none =>
        obtain ⟨a, ha⟩ := hoff i p i.property.1
        obtain ⟨b, hb⟩ := hoff i m i.property.2
        refine ⟨a + b, ?_⟩
        change 2 * (B i p + B i m) = -((a + b : ℕ) : ℤ) * B i i
        rw [Nat.cast_add, mul_add, ha, hb] <;> ring
      | some j =>
        apply hoff i j
        intro he
        exact hne (congrArg some (Subtype.ext he))
