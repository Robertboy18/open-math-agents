import OMAStatements.S_mo_243472
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243472.main) := by
  intro h
  have h0 : OMA.S_mo_243472.IsSVD (0 : OMA.S_mo_243472.Mat 1 1) 1 0 1 := by
    refine ⟨by simp, by simp, ?_, ?_, by simp⟩
    · intro i j _; rfl
    · intro i j; simp
  obtain ⟨u, d, v, -, hd, -, hsvd, -, hd2, -⟩ := h 1 1 0 1 1 0 1 h0
  obtain ⟨a, b, hda, -⟩ := hd2 0 0
  have hev : (fun t : ℝ => |t|) =ᶠ[nhds 0] (fun t => d t 0 0) := by
    filter_upwards [hsvd] with t ht
    obtain ⟨hU, hV, -, hnn, hA⟩ := ht
    have h1 := congrFun (congrFun hU 0) 0
    have h2 := congrFun (congrFun hV 0) 0
    have h3 := congrFun (congrFun hA 0) 0
    simp [Matrix.mul_apply] at h1 h2 h3
    have hu1 : |u t 0 0| = 1 := by
      have : |u t 0 0| * |u t 0 0| = 1 := by rw [abs_mul_abs_self]; exact h1
      nlinarith [abs_nonneg (u t 0 0)]
    have hv1 : |v t 0 0| = 1 := by
      have : |v t 0 0| * |v t 0 0| = 1 := by rw [abs_mul_abs_self]; exact h2
      nlinarith [abs_nonneg (v t 0 0)]
    show |t| = d t 0 0
    have h4 := congrArg abs h3
    rw [abs_mul, abs_mul, hu1, hv1, abs_of_nonneg (hnn 0 0)] at h4
    linarith
  have hab : HasDerivAt (fun t : ℝ => |t|) a 0 := hda.congr_of_eventuallyEq hev
  exact not_differentiableAt_abs_zero hab.differentiableAt
