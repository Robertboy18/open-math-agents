import OMAStatements.S_mo_441614

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_441614.main := by
  intro C instC
  constructor
  · apply (isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent _).2
    intro X p hp
    infer_instance
  · infer_instance
