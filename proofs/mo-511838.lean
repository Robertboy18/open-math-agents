import OMAStatements.S_mo_511838

open OMA.S_mo_511838

def knVal (c : ℕ → ℕ) : ℕ :=
  c 7 * 3960 + (c 11 * 2520 + (c 8 * 3465 + (c 9 * 3080 +
    ((c 10 + 2 * c 5) * 2772 +
      (6 * c 2 + 4 * c 3 + 3 * c 4 + 2 * c 6 + c 12) * 2310))))

lemma knVal_eq (c : ℕ → ℕ) : (knVal c : ℚ) = sumOf c 12 * 27720 := by
  have h : Finset.Icc 2 12 = ({2,3,4,5,6,7,8,9,10,11,12} : Finset ℕ) := by decide
  unfold knVal sumOf
  rw [h]
  norm_num [Finset.sum_insert]
  ring

def knTest : List ℕ → ℕ → Bool
  | [], n => n % 2310 == 0
  | w :: ws, n =>
    (List.range (n / w + 1)).any fun k => knTest ws (n - k * w)

lemma knStep {w n : ℕ} {ws : List ℕ} (hw : 0 < w) (k : ℕ)
    (h : knTest ws n = true) : knTest (w :: ws) (k*w+n) = true := by
  simp only [knTest, List.any_eq_true]
  refine ⟨k, List.mem_range.mpr ?_, ?_⟩
  · apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le hw).2
    omega
  · simpa using h

lemma knTest_val (c : ℕ → ℕ) : knTest [3960,2520,3465,3080,2772] (knVal c) = true := by
  unfold knVal
  iterate 5 apply knStep (by decide)
  simp [knTest]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma knBound (n : ℕ) (h : knTest [3960,2520,3465,3080,2772] n = true)
    (hn : n < 27720) : n ≤ 27713 := by
  by_contra! hn'
  interval_cases n <;> revert h <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_511838.main := by
  constructor
  · have he := knVal_eq best
    have hv : knVal best = 27713 := by decide
    rw [hv] at he
    norm_num at he
    linarith
  · intro c hc
    have he := knVal_eq c
    have hlt : (knVal c : ℚ) < 27720 := by linarith
    have hnat : knVal c < 27720 := by exact_mod_cast hlt
    have hub := knBound _ (knTest_val c) hnat
    have hrat : (knVal c : ℚ) ≤ 27713 := by exact_mod_cast hub
    linarith
