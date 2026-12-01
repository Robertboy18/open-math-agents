import OMAStatements.S_arxiv_2306_06532

open OMA.S_arxiv_2306_06532

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_06532.main := by
  intro M N instM instN A C ωA ωC θ φ hθ hφ t li
  have hr (a b c : ℝ) : (a + c) - (b + c) = a - b := by ring
  have hl (a b c : ℝ) : (c + a) - (c + b) = a - b := by ring
  have hfield :
      multiplexField A C (ωA + ωC) (fun p => θ t p.2 + φ t p.1) li =
        kuramotoField A ωA (θ t) li.2 + kuramotoField C ωC (φ t) li.1 := by
    simp only [multiplexField, kuramotoField, hr, hl]
    ring
  rw [hfield]
  exact (hθ t li.2).add (hφ t li.1)
