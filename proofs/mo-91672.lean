import OMAStatements.S_mo_91672
import Mathlib.Tactic.Eval

open OMA.S_mo_91672

namespace EtaVerification

abbrev Row := List ℤ

lemma idle (s : ℕ) (x : Row) (hs : N ≤ s) (hx : x.length = N) :
    mulOneSub s x = x := by
  apply List.ext_getElem
  · simp [mulOneSub, hx]
  · intro i h h'
    have hi : i < N := hx ▸ h'
    simp only [mulOneSub, List.getElem_map, List.getElem_range,
      if_neg (show ¬ s ≤ i by omega), sub_zero]
    exact List.getD_eq_getElem x 0 h'

def traceE (k : ℕ) (x : Row) : List ℕ → List Row
  | [] => []
  | m :: ms =>
    if N ≤ k * (m+1) then traceE k x ms
    else
      let y := mulOneSub (k * (m+1)) x
      y :: traceE k y ms

def checkE (k : ℕ) (z : Row) (x : Row) : List ℕ → List Row → Bool
  | [], _ => x == z
  | m :: ms, t =>
    if N ≤ k * (m+1) then checkE k z x ms t
    else match t with
      | [] => false
      | y :: ys => (mulOneSub (k * (m+1)) x == y) && checkE k z y ms ys

lemma checkE_ok (k : ℕ) (z : Row) (ms : List ℕ) (x : Row) (t : List Row)
    (hx : x.length = N) (h : checkE k z x ms t = true) :
    ms.foldl (fun f m => mulOneSub (k * (m+1)) f) x = z := by
  induction ms generalizing x t with
  | nil => simpa [checkE] using h
  | cons m ms ih =>
    by_cases hm : N ≤ k * (m+1)
    · rw [List.foldl_cons, idle _ _ hm hx]
      apply ih _ _ hx
      simpa [checkE, hm] using h
    · cases t with
      | nil => simp [checkE, hm] at h
      | cons y ys =>
        simp only [checkE, if_neg hm, Bool.and_eq_true, beq_iff_eq] at h
        rw [List.foldl_cons, h.1]
        apply ih y ys _ h.2
        rw [← h.1]
        simp [mulOneSub]

def keys : List ℕ := [1,2,3,4,5,6,7,10,12,14,15,20,21,30,35,42,60,70,105,210]

def eTab : List (ℕ × Row) := eval% keys.map (fun k => (k, eta k))
def tTab : List (ℕ × List Row) :=
  eval% keys.map (fun k => (k, traceE k one (List.range N)))

def ev (k : ℕ) : Row := (eTab.lookup k).getD []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma eTests :
    keys.all (fun k => checkE k (ev k) one (List.range N) ((tTab.lookup k).getD [])) = true := by
  decide +kernel

lemma ev_ok {k : ℕ} (hk : k ∈ keys) : eta k = ev k :=
  checkE_ok _ _ _ _ _ (by simp [one]) (List.all_eq_true.mp eTests k hk)

def inputs : List (List ℕ) := [
  [1,12,15,20], [3,4,5,60], [2,6,10,30], [1,30,35,42], [3,10,14,105],
  [2,15,21,70], [5,6,7,210], [1,3,5,15], [1,2,15,30], [3,5,6,10]]

def pTab : List (List ℕ × Row) := eval% inputs.map (fun ks => (ks, P ks))
def pTr : List (List ℕ × List Row) :=
  eval% inputs.map (fun ks => (ks, (ks.scanl (fun x k => mul x (ev k)) one).tail))

def pv (ks : List ℕ) : Row := (pTab.lookup ks).getD []

def checkP (z : Row) (x : Row) : List ℕ → List Row → Bool
  | [], _ => x == z
  | _ :: _, [] => false
  | k :: ks, y :: ys =>
    keys.contains k && (mul x (ev k) == y) && checkP z y ks ys

lemma checkP_ok (z x : Row) (ks : List ℕ) (t : List Row)
    (h : checkP z x ks t = true) :
    ks.foldl (fun f k => mul f (eta k)) x = z := by
  induction ks generalizing x t with
  | nil => simpa [checkP] using h
  | cons k ks ih =>
    cases t with
    | nil => simp [checkP] at h
    | cons y ys =>
      simp only [checkP, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
      rw [List.foldl_cons, ev_ok h.1.1, h.1.2]
      exact ih _ _ h.2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma pTests :
    inputs.all (fun ks => checkP (pv ks) one ks ((pTr.lookup ks).getD [])) = true := by
  decide +kernel

lemma pv_ok (ks : List ℕ) (hk : ks ∈ inputs) : P ks = pv ks :=
  checkP_ok _ _ _ _ (List.all_eq_true.mp pTests ks hk)

end EtaVerification

open EtaVerification

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem OMA.solution : type_of% @OMA.S_mo_91672.main := by
  simp (disch := decide) only [pv_ok]
  decide +kernel
