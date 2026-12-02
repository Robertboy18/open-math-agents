import OMAStatements.S_mo_320157

open OMA.S_mo_320157

theorem OMA.solution : type_of% @OMA.S_mo_320157.main := by
  intro X T one e hp he
  obtain ⟨n, r, hr⟩ := hp.2.2 e e
  have hfix : T^[n] (e, e) = (e, e) := by
    apply Function.iterate_fixed
    exact (he e).1
  exact congrArg Prod.fst (hfix.symm.trans hr)
