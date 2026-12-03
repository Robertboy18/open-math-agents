import OMAStatements.S_mo_365392

open OMA.S_mo_365392

namespace GapAux

lemma weight_one : gapWeight 1 = 2 := Nat.nth_prime_zero_eq_two

lemma weight_lb (a : ℕ) : a + 1 ≤ gapWeight a := by
  unfold gapWeight
  have := Nat.add_two_le_nth_prime (a - 1)
  omega

lemma weight_lb_large (a : ℕ) (ha : 3 ≤ a) : a + 2 ≤ gapWeight a := by
  have h := (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime).add_le_nat
    (a - 3) 2
  rw [Nat.nth_prime_two_eq_five, show a - 3 + 2 = a - 1 by omega] at h
  unfold gapWeight
  omega

lemma list_lb (l : List ℕ) : l.sum + 1 ≤ (l.map gapWeight).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := Nat.mul_le_mul (weight_lb a) ih
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    nlinarith only [h, Nat.zero_le (a * l.sum)]

lemma sum_small (l : List ℕ) (pos : ∀ a ∈ l, 0 < a)
    (he : (l.map gapWeight).prod = l.sum + 1) : l.sum ≤ 2 := by
  cases l with
  | nil => simp
  | cons a l =>
    have hp := pos a (by simp)
    have hl := list_lb l
    have hm := Nat.mul_le_mul (weight_lb a) hl
    simp only [List.sum_cons, List.map_cons, List.prod_cons] at he
    have hz : a * l.sum = 0 := by
      apply le_antisymm _ (Nat.zero_le _)
      nlinarith only [hm, he]
    have ht : l.sum = 0 := (Nat.mul_eq_zero.mp hz).resolve_left (by omega)
    have hw := Nat.mul_le_mul_left (gapWeight a) hl
    rw [ht] at hw he
    simp only [Nat.zero_add, Nat.add_zero, Nat.mul_one] at hw he
    have ha : a ≤ 2 := by
      by_contra! hb
      have := weight_lb_large a (by omega)
      omega
    simpa [ht] using ha

lemma one_of_even (l : List ℕ) (pos : ∀ a ∈ l, 0 < a)
    (hd : 2 ∣ (l.map gapWeight).prod) : 1 ∈ l := by
  induction l with
  | nil => norm_num at hd
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases Nat.prime_two.dvd_mul.mp hd with h | h
    · have hp : (gapWeight a).Prime := Nat.prime_nth_prime (a - 1)
      have hw := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 2)).mp h
      have := weight_lb a
      have := pos a (by simp)
      exact List.mem_cons.mpr (Or.inl (by omega))
    · exact List.mem_cons.mpr (Or.inr (ih (fun b hb => pos b (by simp [hb])) h))

lemma first_prime {p s ks} (c : GapChain p s ks) : p.Prime := by
  cases c <;> assumption

lemma chain_pos {p s ks} (c : GapChain p s ks) : ∀ a ∈ ks, 0 < a := by
  induction c with
  | single => simp
  | step hp ho hk he hg tail ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact hk
    · exact ih a h

lemma span_eq {p s ks} (c : GapChain p s ks) : s = p + 2 * ks.sum := by
  induction c with
  | single => simp
  | step hp ho hk he hg tail ih =>
    simp only [List.sum_cons]
    omega

lemma twin_of_mem {p s ks} (c : GapChain p s ks) :
    1 ∈ ks → ∃ t ≥ p, t.Prime ∧ (t + 2).Prime := by
  induction c with
  | single => simp
  | @step p q s k ks hp ho hk he hg tail ih =>
    intro h
    rcases List.mem_cons.mp h with h | h
    · have hq := first_prime tail
      have hq' : q = p + 2 := by omega
      exact ⟨p, le_rfl, hp, hq' ▸ hq⟩
    · obtain ⟨t, ht, htp, htq⟩ := ih h
      exact ⟨t, by omega, htp, htq⟩

end GapAux

open GapAux

theorem OMA.solution : type_of% @OMA.S_mo_365392.main := by
  constructor
  · intro h N
    obtain ⟨n, hn, hf⟩ := h (N + 3)
    rcases hf with ⟨_, _, r, l, hl, c, he⟩
    have hp := (first_prime c).two_le
    have hs := span_eq c
    have hr : l.sum = r := by omega
    have hpos := chain_pos c
    have hm := one_of_even l hpos ⟨r, he⟩
    have hperm := List.perm_cons_erase hm
    have hsum := hperm.sum_eq
    have hprod := (hperm.map gapWeight).prod_eq
    simp only [List.sum_cons] at hsum
    simp only [List.map_cons, List.prod_cons, weight_one] at hprod
    have he' : ((l.erase 1).map gapWeight).prod = (l.erase 1).sum + 1 := by omega
    have hb := sum_small _ (fun a ha => hpos a (List.mem_of_mem_erase ha)) he'
    obtain ⟨t, ht, htp, htq⟩ := twin_of_mem c hm
    exact ⟨t, by omega, htp, htq⟩
  · intro h N
    obtain ⟨p, hN, hp, hq⟩ := h (N + 3)
    have hn : ¬(p + 1).Prime := by
      intro h1
      have := hp.eq_two_or_odd
      have := h1.eq_two_or_odd
      omega
    have hs : p + 1 - 1 = p := by omega
    have ht : p + 1 + 1 = p + 2 := by omega
    refine ⟨p + 1, by omega, by omega, hn, 1, [1], ?_, ?_, ?_⟩
    · constructor
      · exact ⟨by decide, hs.symm ▸ hp, ht.symm ▸ hq⟩
      · intro s hs'
        exact hs'.1
    · rw [hs, ht]
      apply GapChain.step hp (by omega) (by decide) (by omega)
      · intro j hj hj'
        have : j = p + 1 := by omega
        simpa [this] using hn
      · exact GapChain.single _ hq (by omega)
    · simp [weight_one]
