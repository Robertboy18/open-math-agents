import OMAStatements.S_arxiv_2609_27799

open OMA.S_arxiv_2609_27799

lemma pentagon_coords (a b c d e : ℤ) :
    combination a b c d e =
      (-b - c + d + e, a + b - c - d, b + 3*c + d) := by
  apply Prod.ext
  · change a*0 + b*(-1) + c*(-1) + d*1 + e*1 = _
    ring
  · apply Prod.ext
    · change a*1 + b*1 + c*(-1) + d*(-1) + e*0 = _
      ring
    · change a*0 + b*1 + c*3 + d*1 + e*0 = _
      ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_27799.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y, z⟩
    refine ⟨y-z, z, 0, 0, x+z, ?_⟩
    rw [pentagon_coords]
    congr 1
    · ring
    · congr 1 <;> ring
  · decide
  · decide
  · intro a b c d e
    rw [pentagon_coords]
    change ((-b - c + d + e, a + b - c - d, b + 3*c + d) =
      ((0 : ℤ), (0 : ℤ), (0 : ℤ))) ↔ _
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hy, hz⟩
      refine ⟨(c, c+d), ?_, ?_⟩
      · dsimp
        exact ⟨by omega, by omega, rfl, by omega, by omega⟩
      · rintro ⟨s,t⟩ ⟨_, _, hc, hd, _⟩
        apply Prod.ext <;> dsimp at * <;> omega
    · rintro ⟨⟨s,t⟩, ⟨ha,hb,hc,hd,he⟩, _⟩
      dsimp at ha hb hc hd he
      exact ⟨by omega, by omega, by omega⟩
