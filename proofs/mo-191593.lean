import OMAStatements.S_mo_191593

namespace ParkerWitness

def entries : Fin 10 → Fin 10 → Nat :=
  ![![0, 47, 18, 76, 29, 93, 85, 34, 61, 52],
    ![86, 11, 57, 28, 70, 39, 94, 45, 2, 63],
    ![95, 80, 22, 67, 38, 71, 49, 56, 13, 4],
    ![59, 96, 81, 33, 7, 48, 72, 60, 24, 15],
    ![73, 69, 90, 82, 44, 17, 58, 1, 35, 26],
    ![68, 74, 9, 91, 83, 55, 27, 12, 46, 30],
    ![37, 8, 75, 19, 92, 84, 66, 23, 50, 41],
    ![14, 25, 36, 40, 51, 62, 3, 77, 88, 99],
    ![21, 32, 43, 54, 65, 6, 10, 89, 97, 78],
    ![42, 53, 64, 5, 16, 20, 31, 98, 79, 87]]

def digits (n : Nat) : Fin 10 × Fin 10 :=
  (⟨(n / 10) % 10, Nat.mod_lt _ (by decide)⟩,
   ⟨n % 10, Nat.mod_lt _ (by decide)⟩)

def tens (i j : Fin 10) : Fin 10 := (digits (entries i j)).1

def units (i j : Fin 10) : Fin 10 := (digits (entries i j)).2

-- Outside the bottom right block the inverse has the same entries.
def recover (p : Fin 10 × Fin 10) : Fin 10 × Fin 10 :=
  digits (match p.1.val, p.2.val with
    | 7, 8 => 89
    | 7, 9 => 98
    | 8, 7 => 99
    | 8, 8 => 78
    | 8, 9 => 87
    | 9, 7 => 88
    | 9, 8 => 97
    | 9, 9 => 79
    | _, _ => entries p.1 p.2)

lemma roundTrip : ∀ i j : Fin 10, recover (tens i j, units i j) = (i, j) := by
  decide +kernel

end ParkerWitness

open ParkerWitness

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_191593.main := by
  refine ⟨tens, units, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · change ∀ i a b : Fin 10, tens i a = tens i b → a = b
    decide +kernel
  · change ∀ j a b : Fin 10, tens a j = tens b j → a = b
    decide +kernel
  · change ∀ i a b : Fin 10, units i a = units i b → a = b
    decide +kernel
  · change ∀ j a b : Fin 10, units a j = units b j → a = b
    decide +kernel
  · intro ⟨a, b⟩ ⟨c, d⟩ h
    exact (roundTrip a b).symm.trans ((congrArg recover h).trans (roundTrip c d))
