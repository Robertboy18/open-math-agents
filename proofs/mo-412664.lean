import OMAStatements.S_mo_412664
import Mathlib.Combinatorics.SetFamily.LYM

open OMA.S_mo_412664

lemma rank_from_end_bound {m n : ℕ} (f : Fin m → Fin n) (hf : StrictMono f)
    (k : ℕ) (hm : k < m) (hn : k < n) :
    (f ⟨m - 1 - k, by omega⟩).val ≤ n - 1 - k := by
  induction k with
  | zero =>
    have H := (f ⟨m - 1 - 0, by omega⟩).isLt
    omega
  | succ k ih =>
    have H := ih (by omega) (by omega)
    have ltidx : (⟨m - 1 - (k + 1), by omega⟩ : Fin m) <
        ⟨m - 1 - k, by omega⟩ := by
      change m - 1 - (k + 1) < m - 1 - k
      omega
    have H' := hf ltidx
    change (f ⟨m - 1 - (k + 1), _⟩).val < (f ⟨m - 1 - k, _⟩).val at H'
    omega

lemma prec_of_support_subset {n : ℕ} {x y : Finset (Fin n)} (h : x ⊆ y) :
    prec x y := by
  refine ⟨Finset.card_le_card h, ?_⟩
  intro k hx hy
  let g : Fin x.card → y := fun i =>
    ⟨x.orderEmbOfFin rfl i, h (x.orderEmbOfFin_mem rfl i)⟩
  have hg : StrictMono g := by
    intro i j hij
    exact (x.orderEmbOfFin rfl).strictMono hij
  let e : Fin y.card ≃o y := y.orderIsoOfFin rfl
  let i : Fin x.card := ⟨x.card - 1 - k, by omega⟩
  let j : Fin y.card := ⟨y.card - 1 - k, by omega⟩
  have hij : e.symm (g i) ≤ j :=
    rank_from_end_bound (fun t => e.symm (g t)) (e.symm.strictMono.comp hg) k hx hy
  have H := e.monotone hij
  rw [e.apply_symm_apply] at H
  exact H

theorem OMA.solution : type_of% @OMA.S_mo_412664.main := by
  intro n A hA
  have h : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n))) := by
    intro x hx y hy hne hxy
    exact hA hx hy hne (prec_of_support_subset hxy)
  simpa using h.sperner
