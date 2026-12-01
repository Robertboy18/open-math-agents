import OMAStatements.S_mo_487408

set_option maxHeartbeats 4000000 in
lemma OMA.mo487408_hlawka (s t b : ℝ) :
    0 ≤ |s + t + b| + |-s + b| + |-t + b| + 3 * |b| - 2 * |t / 2 + b| - 2 * |s / 2 + b|
      - 2 * |-s / 2 - t / 2 + b| := by
  rcases abs_cases (s + t + b) with h1 | h1 <;> rcases abs_cases (-s + b) with h2 | h2 <;>
  rcases abs_cases (-t + b) with h3 | h3 <;> rcases abs_cases b with h4 | h4 <;>
  rcases abs_cases (t / 2 + b) with h5 | h5 <;> rcases abs_cases (s / 2 + b) with h6 | h6 <;>
  rcases abs_cases (-s / 2 - t / 2 + b) with h7 | h7 <;> linarith [h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1]

def OMA.mo487408_p (s t : ℝ) : (Set.univ : Set (Fin 2 → ℝ)) := ⟨![s, t], trivial⟩

def OMA.mo487408_F : ↥(Set.univ : Set (Fin 2 → ℝ)) → ℝ := fun x =>
  (Finset.univ : Finset (Fin 3)).sup' ⟨⟨0, by norm_num⟩, Finset.mem_univ _⟩
    (fun k => (![0, x.1 0, x.1 1] : Fin 3 → ℝ) k)

lemma OMA.mo487408_F_le (s t c : ℝ) (h0 : 0 ≤ c) (hs : s ≤ c) (ht : t ≤ c) :
    OMA.mo487408_F (OMA.mo487408_p s t) ≤ c := by
  unfold OMA.mo487408_F
  apply Finset.sup'_le
  intro k _
  fin_cases k <;> simp [OMA.mo487408_p] <;> assumption

lemma OMA.mo487408_le_F (s t : ℝ) (k : Fin 3) :
    (![0, s, t] : Fin 3 → ℝ) k ≤ OMA.mo487408_F (OMA.mo487408_p s t) := by
  unfold OMA.mo487408_F
  exact Finset.le_sup' (fun k => (![0, s, t] : Fin 3 → ℝ) k) (Finset.mem_univ k)

lemma OMA.mo487408_F_mem :
    OMA.mo487408_F ∈ OMA.S_mo_487408.maxAffine (Set.univ : Set (Fin 2 → ℝ)) 3 (by norm_num) := by
  refine ⟨fun k x => (![0, x.1 0, x.1 1] : Fin 3 → ℝ) k, ?_, fun x => rfl⟩
  intro k
  fin_cases k
  · exact ⟨0, 0, fun x => by simp⟩
  · exact ⟨![1, 0], 0, fun x => by simp [dotProduct, Fin.sum_univ_two]⟩
  · exact ⟨![0, 1], 0, fun x => by simp [dotProduct, Fin.sum_univ_two]⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487408.main) := by
  intro h
  have hF := h 2 Set.univ isClosed_univ 3 (by norm_num) OMA.mo487408_F_mem
  obtain ⟨g, ⟨m, _, L, hL, u, b, hg⟩, hfg⟩ := hF (1 / 12) (by norm_num)
  have key : ∀ k, 0 ≤ |L k (OMA.mo487408_p 1 1)| + |L k (OMA.mo487408_p (-1) 0)|
      + |L k (OMA.mo487408_p 0 (-1))| + 3 * |L k (OMA.mo487408_p 0 0)|
      - 2 * |L k (OMA.mo487408_p 0 (1 / 2))| - 2 * |L k (OMA.mo487408_p (1 / 2) 0)|
      - 2 * |L k (OMA.mo487408_p (-1 / 2) (-1 / 2))| := by
    intro k
    obtain ⟨v, c, hv⟩ := hL k
    have e := OMA.mo487408_hlawka (v 0) (v 1) c
    simp only [hv, OMA.mo487408_p, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring_nf
    ring_nf at e
    exact e
  have hsum := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => key k)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have g1 := hg (OMA.mo487408_p 1 1)
  have g2 := hg (OMA.mo487408_p (-1) 0)
  have g3 := hg (OMA.mo487408_p 0 (-1))
  have g4 := hg (OMA.mo487408_p 0 0)
  have g5 := hg (OMA.mo487408_p 0 (1 / 2))
  have g6 := hg (OMA.mo487408_p (1 / 2) 0)
  have g7 := hg (OMA.mo487408_p (-1 / 2) (-1 / 2))
  simp only [OMA.mo487408_p, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at g1 g2 g3 g4 g5 g6 g7
  have a1 := abs_lt.mp (hfg (OMA.mo487408_p 1 1))
  have a2 := abs_lt.mp (hfg (OMA.mo487408_p (-1) 0))
  have a3 := abs_lt.mp (hfg (OMA.mo487408_p 0 (-1)))
  have a4 := abs_lt.mp (hfg (OMA.mo487408_p 0 0))
  have a5 := abs_lt.mp (hfg (OMA.mo487408_p 0 (1 / 2)))
  have a6 := abs_lt.mp (hfg (OMA.mo487408_p (1 / 2) 0))
  have a7 := abs_lt.mp (hfg (OMA.mo487408_p (-1 / 2) (-1 / 2)))
  have f1 := OMA.mo487408_F_le 1 1 1 (by norm_num) (by norm_num) (by norm_num)
  have f2 := OMA.mo487408_F_le (-1) 0 0 (by norm_num) (by norm_num) (by norm_num)
  have f3 := OMA.mo487408_F_le 0 (-1) 0 (by norm_num) (by norm_num) (by norm_num)
  have f4 := OMA.mo487408_F_le 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  have f5 : (1 / 2 : ℝ) ≤ _ := OMA.mo487408_le_F 0 (1 / 2) 2
  have f6 : (1 / 2 : ℝ) ≤ _ := OMA.mo487408_le_F (1 / 2) 0 1
  have f7 : (0 : ℝ) ≤ _ := OMA.mo487408_le_F (-1 / 2) (-1 / 2) 0
  simp only [OMA.mo487408_p] at hsum g1 g2 g3 g4 g5 g6 g7 a1 a2 a3 a4 a5 a6 a7 f1 f2 f3 f4 f5 f6 f7
  linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2, a7.1, a7.2]
