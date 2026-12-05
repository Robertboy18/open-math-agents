import OMAStatements.S_mo_149802

theorem OMA.solution : type_of% @OMA.S_mo_149802.main := by
  intro α L
  constructor
  · rintro ⟨σ, _, M, rfl⟩
    refine ⟨fun u v => ∀ s, M.evalFrom s u = M.evalFrom s v,
      ⟨fun _ _ => rfl, fun h s => (h s).symm, fun h1 h2 s => (h1 s).trans (h2 s)⟩, ?_, ?_, ?_⟩
    · intro x y u v h s
      simp only [DFA.evalFrom_of_append]
      rw [h]
    · have hinj : Function.Injective
          (Quot.lift (r := fun u v => ∀ s, M.evalFrom s u = M.evalFrom s v)
            (fun (u : List α) (s : σ) => M.evalFrom s u) (fun u v h => funext h)) := by
        intro a b
        induction a using Quot.ind
        induction b using Quot.ind
        intro h
        exact Quot.sound (fun s => congrFun h s)
      exact Finite.of_injective _ hinj
    · intro u v h
      have := h M.start
      simp only [DFA.mem_accepts, DFA.eval]
      rw [this]
  · rintro ⟨r, hr, hcong, hfin, hsat⟩
    haveI : Fintype (Quot r) := Fintype.ofFinite _
    let M : DFA α (Quot r) :=
      { step := fun q a => Quot.map (fun u => u ++ [a])
          (fun u v h => by simpa using hcong [] [a] u v h) q
        start := Quot.mk r []
        accept := {q | ∃ u ∈ L, Quot.mk r u = q} }
    have key : ∀ w : List α, M.evalFrom M.start w = Quot.mk r w := by
      intro w
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w a ih =>
        rw [DFA.evalFrom_append_singleton, ih]
        rfl
    refine ⟨Quot r, inferInstance, M, ?_⟩
    ext w
    rw [DFA.mem_accepts, DFA.eval, key]
    constructor
    · rintro ⟨u, hu, h⟩
      exact (hsat u w ((Equivalence.quot_mk_eq_iff hr u w).1 h)).1 hu
    · intro hw
      exact ⟨w, hw, rfl⟩
