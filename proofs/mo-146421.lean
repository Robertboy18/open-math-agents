import OMAStatements.S_mo_146421

open MeasureTheory Filter Topology OMA.S_mo_146421

lemma mo146421_iter (μ : ℕ → ENNReal) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (C : ℕ → Ω → S)
    (h0 : ∀ᵐ ω ∂P, C 0 ω = (1,1))
    (hstep : ∀ n (f : S → ENNReal), ∫⁻ ω, f (C (n+1) ω) ∂P = ∫⁻ ω, step μ f (C n ω) ∂P) :
    ∀ n (f : S → ENNReal), ∫⁻ ω, f (C n ω) ∂P = ((step μ)^[n] f) (1,1) := by
  intro n
  induction n with
  | zero =>
    intro f
    have : (fun ω => f (C 0 ω)) =ᵐ[P] fun _ => f (1,1) := by
      filter_upwards [h0] with ω hω
      rw [hω]
    rw [lintegral_congr_ae this, lintegral_const, measure_univ, mul_one]
    rfl
  | succ n ih =>
    intro f
    rw [hstep n f, ih (step μ f), Function.iterate_succ_apply]

theorem OMA.solution : type_of% @OMA.S_mo_146421.main := by
  intro μ _ Ω _ P _ C Z hC _ h0 hstep hlim g hg hg1
  have key := mo146421_iter μ P C h0 hstep
  have e : (fun n => ((step μ)^[n] (g ∘ frac)) (1,1)) =
      fun n => ∫⁻ ω, (g ∘ frac) (C n ω) ∂P := by
    funext n
    rw [key n (g ∘ frac)]
  rw [e]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => (1 : ENNReal)) ?_ ?_ ?_ ?_
  · intro n
    exact (measurable_of_countable (g ∘ frac)).comp (hC n)
  · intro n
    exact Eventually.of_forall fun ω => hg1 _
  · simp
  · filter_upwards [hlim] with ω hω
    exact (hg.tendsto _).comp hω
