import OMAStatements.S_mo_154784

theorem mo154784_locconst (f : ℝ → ℝ) (hf : Continuous f) (c : ℝ) (hc : 0 < c)
    (h : ∀ s, ∃ n : ℤ, f s = c * n) (t : ℝ) :
    f =ᶠ[nhds t] fun _ => f t := by
  have hev : ∀ᶠ s in nhds t, f s ∈ Set.Ioo (f t - c) (f t + c) :=
    hf.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hev] with s hs
  obtain ⟨n, hn⟩ := h s
  obtain ⟨n', hn'⟩ := h t
  rw [hn, hn'] at hs
  rw [hn, hn']
  have h1 : ((n : ℝ) - n') < 1 := by
    have := hs.2
    have : c * ((n : ℝ) - n') < c * 1 := by nlinarith
    exact lt_of_mul_lt_mul_left this hc.le
  have h2 : -1 < ((n : ℝ) - n') := by
    have := hs.1
    have : c * (-1) < c * ((n : ℝ) - n') := by nlinarith
    exact lt_of_mul_lt_mul_left this hc.le
  have h3 : ((n - n' : ℤ) : ℝ) < 1 := by push_cast; exact h1
  have h4 : (-1 : ℝ) < ((n - n' : ℤ) : ℝ) := by push_cast; exact h2
  have h5 : n - n' < 1 := by exact_mod_cast h3
  have h6 : -1 < n - n' := by exact_mod_cast h4
  have : n = n' := by omega
  rw [this]

theorem mo154784_key (f g : ℝ → ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (c : ℝ) (hc : 0 < c) (h : ∀ s, ∃ n : ℤ, f s - g s = c * n) (t : ℝ) :
    HasDerivAt f (deriv g t) t := by
  have hd : Continuous (fun s => f s - g s) := (hf.sub hg).continuous
  have hloc := mo154784_locconst (fun s => f s - g s) hd c hc h t
  have h0 : HasDerivAt (fun s => f s - g s) 0 t :=
    (hasDerivAt_const t (f t - g t)).congr_of_eventuallyEq hloc
  have h1 := (hg t).hasDerivAt.add h0
  rw [add_zero] at h1
  have e : (g + fun s => f s - g s) = f := by
    funext s
    simp only [Pi.add_apply]
    ring
  rw [e] at h1
  exact h1

theorem OMA.solution : type_of% @OMA.S_mo_154784.main := by
  intro L ι _ ℏ hℏ Λ hΛopen hΛcover S hS m hBS
  have hcov : ∀ x : L, ∃ α, x ∈ Λ α := fun x => by
    have : x ∈ ⋃ α, Λ α := by rw [hΛcover]; exact Set.mem_univ x
    exact Set.mem_iUnion.1 this
  have hc : 0 < Real.pi * ℏ / 2 := by positivity
  have hpart : ∀ α β t x, x ∈ Λ α → x ∈ Λ β →
      HasDerivAt (fun s => S α s x) (deriv (fun s => S β s x) t) t := by
    intro α β t x hα hβ
    refine mo154784_key (fun s => S α s x) (fun s => S β s x) (hS α x hα) (hS β x hβ)
      (Real.pi * ℏ / 2) hc ?_ t
    intro s
    obtain ⟨k, hk⟩ := hBS α β s x hα hβ
    refine ⟨m α β s x + 4 * k, ?_⟩
    rw [hk]
    push_cast
    ring
  refine ⟨fun t x => deriv (fun s => S (Classical.choose (hcov x)) s x) t, ?_, ?_⟩
  · intro α t x hα
    exact hpart α _ t x hα (Classical.choose_spec (hcov x))
  · intro hcont
    rw [continuous_iff_continuousAt]
    intro p
    obtain ⟨α, hα⟩ := hcov p.2
    have hmem : Set.univ ×ˢ Λ α ∈ nhds p :=
      (isOpen_univ.prod (hΛopen α)).mem_nhds ⟨Set.mem_univ _, hα⟩
    have hca := (hcont α).continuousAt hmem
    refine hca.congr ?_
    filter_upwards [hmem] with q hq
    have := hpart α (Classical.choose (hcov q.2)) q.1 q.2 hq.2
      (Classical.choose_spec (hcov q.2))
    exact this.deriv
