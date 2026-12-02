import OMAStatements.S_mo_460936

open OMA.S_mo_460936
open Filter Set
open scoped Topology

lemma regRemZero (c z : ℂ) :
    remainder (fun _ => c) (PowerSeries.C c) 0 z = c := by
  simp [remainder]

lemma regRemSucc (c z : ℂ) (n : ℕ) :
    remainder (fun _ => c) (PowerSeries.C c) (n+1) z = 0 := by
  simp [remainder, PowerSeries.trunc_C]

noncomputable def regConst (a b : ℝ) (c : ℂ) : Stage a b 1 where
  f := fun _ => c
  series := PowerSeries.C c
  holo := differentiableOn_const _
  asymptotic := by
    intro n w
    refine ⟨‖c‖, ?_⟩
    intro z hz
    cases n with
    | zero => simp [regRemZero]
    | succ n => simp [regRemSucc]

lemma regUniformConst (A : Type) :
    Continuous (fun c : ℂ => UniformFun.ofFun (fun _ : A => c)) := by
  suffices h : LipschitzWith 1 (fun c : ℂ => UniformFun.ofFun (fun _ : A => c)) from h.continuous
  apply UniformFun.lipschitzWith_iff.mpr
  intro i x y
  change edist x y ≤ (1 : ENNReal) * edist x y
  simp

lemma regConstCont (a b : ℝ) :
    Continuous[inferInstance, stageTopology a b 1] (regConst a b) := by
  unfold stageTopology
  apply continuous_iInf_rng.mpr
  intro n
  apply continuous_iInf_rng.mpr
  intro w
  apply continuous_induced_rng.mpr
  change Continuous (fun c : ℂ => UniformFun.ofFun (fun z : w.points =>
    remainder (fun _ => c) (PowerSeries.C c) n z))
  cases n with
  | zero =>
    simp only [regRemZero]
    exact regUniformConst _
  | succ n =>
    simp only [regRemSucc]
    exact continuous_const

theorem OMA.solution : type_of% @OMA.S_mo_460936.main := by
  intro a b hab hw hc
  let J := Ideal.span {(PowerSeries.X : PowerSeries ℂ)}
  letI : TopologicalSpace (PowerSeries ℂ) := J.adicTopology
  letI : TopologicalSpace (Stage a b 1) := stageTopology a b 1
  unfold germTopology at hc
  have h₁ := continuous_iSup_dom.mp hc (1 : ℝ)
  have h₂ := continuous_iSup_dom.mp h₁ (zero_lt_one : (0 : ℝ) < 1)
  have h₃ := continuous_coinduced_dom.mp h₂
  have hC : Continuous (fun c : ℂ => PowerSeries.C c) :=
    h₃.comp (regConstCont a b)
  have hj : (J : Set (PowerSeries ℂ)) ∈ 𝓝 (0 : PowerSeries ℂ) := by
    simpa only [pow_one] using J.hasBasis_nhds_zero_adic.mem_of_mem (i := 1) trivial
  have hpre := (hC.continuousAt (x := 0)).preimage_mem_nhds (by
    simpa using hj : (J : Set (PowerSeries ℂ)) ∈ 𝓝 (PowerSeries.C (0 : ℂ)))
  have hs : ({0} : Set ℂ) ∈ 𝓝 (0 : ℂ) := by
    filter_upwards [hpre] with z hz
    change PowerSeries.C z ∈ Ideal.span {(PowerSeries.X : PowerSeries ℂ)} at hz
    simpa only [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff,
      PowerSeries.constantCoeff_C, Set.mem_singleton_iff] using hz
  apply not_isOpen_singleton (0 : ℂ)
  apply isOpen_iff_mem_nhds.mpr
  rintro z (rfl : z = 0)
  exact hs
