/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.ListOps
public import OddPartHooksQuZangConjectureFails.SpecDefsRec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fast pure-kernel evaluation of the 644 endpoint signs of Theorem `thm:compD`

Proves the numerical inequalities from which `CompDEndpoints.lean` derives `Spec.CompDEndpointAt c`
at every remaining finite endpoint `20 ≤ c ≤ 663`, in pure-kernel Lean 4 (`decide +kernel`, zero
`sorry`, zero `native_decide`, standard axioms only) using three layers:

1. `O(N)` Okasaki-queue recurrence passes (`ListOps.div1MinusList`, `div1PlusList`) and
   strict convolution (`convList`) compute `p(0..331)`, `T(0..331)`, `alt(0..127)`,
   `C(0..255)`, and `R_0(0..49), R_1(0..49)` with exact `PrefixEq` proofs against the
   frozen definitions `Spec.pArr`, `Spec.lArr`, `Spec.altArr`, `Spec.cArr`, `Spec.rArr`.
2. Direct cutoff verification lowers `5 T(s) < s p(s)` from `s ≥ 332` down to `s ≥ 128`
   (settling odd `257 ≤ c ≤ 663`) and proves `4 T(s) + p(s) ≤ s p(s)` for `70 ≤ s ≤ 331`
   (settling even `140 ≤ c ≤ 662`).
3. `R`-free inequalities (using `Rrow_odd_excess_le` and `Rrow_one_le_zero`) settle all
   odd `51 ≤ c ≤ 255` (`25 ≤ s ≤ 127`) and all even `20 ≤ c ≤ 138` (`10 ≤ s ≤ 69`),
   leaving only 15 small odd complements `c ∈ {21, 23, ..., 49}` verified directly via
   memoized `img01`.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.CompDEndpointsCore

open OddPartHooksQuZangConjectureFails
open OddPartHooksQuZangConjectureFails.Series
open OddPartHooksQuZangConjectureFails.ListOps

/-! ## Section 1: Exact bridges between `Series.div1Minus`, `Spec.divX`, and `Spec.divXNeg` -/

lemma divX_rec {a : Nat} (ha : 1 ≤ a) (f : Nat → Int) (n : Nat) :
    Spec.divX a f n = f n + if a ≤ n then Spec.divX a f (n - a) else 0 := by
  have key : ∀ N, ((List.range (N + 1)).map (fun j => f (n - j * a))).sum =
      f n + ((List.range N).map (fun j => f (n - a - j * a))).sum := by
    intro N
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [Nat.zero_mul, Nat.sub_zero]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]
    congr 1
    omega
  by_cases han : a ≤ n
  · simp only [han, ↓reduceIte]
    unfold Spec.divX
    rw [Nat.div_eq_sub_div (by omega) han, key]
  · simp only [han, ↓reduceIte]
    unfold Spec.divX
    rw [Nat.div_eq_of_lt (by omega)]
    simp

lemma div1Minus_eq_divX {a : Nat} (ha : 1 ≤ a) (f : Nat → Int) :
    ∀ n : Nat, div1Minus a f n = Spec.divX a f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [div1Minus_eq_rec ha f n, divX_rec ha f n]
    by_cases h : a ≤ n
    · simp only [h, ↓reduceIte, ih (n - a) (by omega)]
    · simp only [h, ↓reduceIte]

lemma prefixEq_divXList {a L : Nat} {xs : List Int} {f : Nat → Int}
    (ha : 1 ≤ a) (hp : PrefixEq L xs f) :
    PrefixEq L (div1MinusList a xs) (Spec.divX a f) := by
  have h := prefixEq_div1MinusList ha hp
  refine ⟨h.1, fun i hi => ?_⟩
  rw [h.2 i hi, div1Minus_eq_divX ha f i]

lemma divX_lt {a : Nat} (ha : 1 ≤ a) (f : Nat → Int) {n : Nat} (hn : n < a) :
    Spec.divX a f n = f n := by
  rw [divX_rec ha f n]
  simp only [show ¬ a ≤ n by omega, ↓reduceIte, add_zero]

lemma pArr_eq_diag : ∀ {m s : Nat}, s ≤ m → Spec.pArr m s = Spec.pArr s s := by
  intro m
  induction m with
  | zero =>
    intro s hs
    have hs0 : s = 0 := by omega
    subst hs0; rfl
  | succ m ih =>
    intro s hs
    by_cases hsm : s ≤ m
    · show Spec.divX (m + 1) (Spec.pArr m) s = Spec.pArr s s
      rw [divX_lt (by omega) _ (by omega)]
      exact ih hsm
    · have hsm1 : s = m + 1 := by omega
      subst hsm1; rfl

lemma divXNeg_rec {a : Nat} (ha : 1 ≤ a) (f : Nat → Int) (n : Nat) :
    Spec.divXNeg a f n = f n - if a ≤ n then Spec.divXNeg a f (n - a) else 0 := by
  have key : ∀ N,
      ((List.range (N + 1)).map (fun j => if j % 2 = 0 then f (n - j * a) else -f (n - j * a))).sum =
      f n - ((List.range N).map (fun j => if j % 2 = 0 then f (n - a - j * a) else -f (n - a - j * a))).sum := by
    intro N
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_mul, Nat.sub_zero]
    have hneg : ∀ (l : List Int), (l.map (fun x => -x)).sum = -l.sum := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih => simp [ih]; ring
    have hmap :
        (List.range N).map ((fun j => if j % 2 = 0 then f (n - j * a) else -f (n - j * a)) ∘ Nat.succ) =
        ((List.range N).map (fun j => if j % 2 = 0 then f (n - a - j * a) else -f (n - a - j * a))).map (fun x => -x) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      have hsub : n - (j + 1) * a = n - a - j * a := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hsub]
      by_cases hj : j % 2 = 0
      · have hj1 : ¬ (j + 1) % 2 = 0 := by omega
        simp [hj, hj1]
      · have hj1 : (j + 1) % 2 = 0 := by omega
        simp [hj, hj1]
    rw [hmap, hneg]
    ring
  by_cases han : a ≤ n
  · simp only [han, ↓reduceIte]
    unfold Spec.divXNeg
    rw [Nat.div_eq_sub_div (by omega) han, key]
  · simp only [han, ↓reduceIte]
    unfold Spec.divXNeg
    rw [Nat.div_eq_of_lt (by omega)]
    simp

lemma divXNeg_lt {a : Nat} (ha : 1 ≤ a) (f : Nat → Int) {n : Nat} (hn : n < a) :
    Spec.divXNeg a f n = f n := by
  rw [divXNeg_rec ha f n]
  simp only [show ¬ a ≤ n by omega, ↓reduceIte, sub_zero]

lemma altArr_eq_diag : ∀ {m s : Nat}, s ≤ m → Spec.altArr m s = Spec.altArr s s := by
  intro m
  induction m with
  | zero =>
    intro s hs
    have hs0 : s = 0 := by omega
    subst hs0; rfl
  | succ m ih =>
    intro s hs
    by_cases hsm : s ≤ m
    · show Spec.divXNeg (m + 1) (Spec.altArr m) s = Spec.altArr s s
      rw [divXNeg_lt (by omega) _ (by omega)]
      exact ih hsm
    · have hsm1 : s = m + 1 := by omega
      subst hsm1; rfl

/-! ## Section 2: Strict `O(N)` Okasaki-queue `div1PlusList` for `Spec.divXNeg` -/

def div1PlusGo (q : List Int × List Int) : List Int → List Int → List Int
  | [], acc => acc.reverse
  | x :: xs, acc =>
    let p := popQ q
    strictInt (x - p.1) fun y => div1PlusGo (pushQ y p.2) xs (y :: acc)

def div1PlusList (a : Nat) (xs : List Int) : List Int :=
  if a = 0 then xs
  else div1PlusGo (List.replicate a 0, []) xs []

private lemma div1PlusGo_spec (a : Nat) (ha : 1 ≤ a) (f : Nat → Int) :
    ∀ (xs : List Int) (k : Nat) (q : List Int × List Int) (acc : List Int),
      acc.length = k →
      (∀ i < k, acc.reverse.getD i 0 = Spec.divXNeg a f i) →
      (qToList q).length = a →
      (∀ j < a, (qToList q).getD j 0 = if a ≤ k + j then Spec.divXNeg a f (k + j - a) else 0) →
      (∀ t < xs.length, xs.getD t 0 = f (k + t)) →
      PrefixEq (k + xs.length) (div1PlusGo q xs acc) (Spec.divXNeg a f)
  | [], k, _, acc, hacc_len, hacc, _, _, _ => by
    unfold div1PlusGo
    refine ⟨by simp [hacc_len], fun i hi => hacc i (by omega)⟩
  | x :: xs, k, q, acc, hacc_len, hacc, hq_len, hq, hxs => by
    unfold div1PlusGo
    rw [strictInt_eq]
    have hq_ne : qToList q ≠ [] := by
      intro he; rw [he] at hq_len; simp at hq_len; omega
    have hpop := qToList_popQ hq_ne
    set p := popQ q
    have hp1 : p.1 = if a ≤ k then Spec.divXNeg a f (k - a) else 0 := by
      have h0 := hq 0 (by omega)
      rw [← hpop] at h0
      simpa using h0
    have hx : x = f k := by
      have h0 := hxs 0 (by simp)
      simpa using h0
    have hy : x - p.1 = Spec.divXNeg a f k := by
      rw [hx, hp1, ← divXNeg_rec ha f k]
    have hq'_list : qToList (pushQ (x - p.1) p.2) = qToList p.2 ++ [x - p.1] :=
      qToList_pushQ (x - p.1) p.2
    have hp2_len : (qToList p.2).length = a - 1 := by
      have := congrArg List.length hpop
      simp at this; omega
    have hq'_len : (qToList (pushQ (x - p.1) p.2)).length = a := by
      rw [hq'_list, List.length_append, hp2_len]; simp; omega
    have hacc'_len : ((x - p.1) :: acc).length = k + 1 := by simp [hacc_len]
    have hacc' : ∀ i < k + 1, ((x - p.1) :: acc).reverse.getD i 0 = Spec.divXNeg a f i := by
      intro i hi
      rw [List.reverse_cons]
      by_cases hik : i < k
      · have h1 : i < acc.reverse.length := by simp [hacc_len, hik]
        rw [getD_eq_getElem_int (by simp [hacc_len]; omega), List.getElem_append_left h1,
          ← getD_eq_getElem_int h1]
        exact hacc i hik
      · have hieq : i = k := by omega
        rw [hieq]
        have hlen : acc.reverse.length = k := by simp [hacc_len]
        rw [getD_eq_getElem_int (by simp [hlen]), List.getElem_append_right (by omega)]
        simp [hlen, hy]
    have hq' : ∀ j < a, (qToList (pushQ (x - p.1) p.2)).getD j 0 =
        if a ≤ (k + 1) + j then Spec.divXNeg a f ((k + 1) + j - a) else 0 := by
      intro j hj
      rw [hq'_list]
      by_cases hja : j < a - 1
      · have hj' : j < (qToList p.2).length := by omega
        rw [getD_eq_getElem_int (by rw [List.length_append]; omega), List.getElem_append_left hj']
        have hprev := hq (j + 1) (by omega)
        rw [← hpop] at hprev
        have hlt : j + 1 < (p.1 :: qToList p.2).length := by simp [hp2_len]; omega
        rw [getD_eq_getElem_int hlt, List.getElem_cons_succ] at hprev
        rw [hprev]
        have h1 : k + (j + 1) = k + 1 + j := by omega
        rw [h1]
      · have hjeq : j = a - 1 := by omega
        rw [hjeq]
        rw [getD_eq_getElem_int (by rw [List.length_append, hp2_len]; simp),
          List.getElem_append_right (by omega)]
        simp only [hp2_len, Nat.sub_self, List.getElem_cons_zero]
        have hle : a ≤ k + 1 + (a - 1) := by omega
        have hsub : k + 1 + (a - 1) - a = k := by omega
        simp [hle, hsub, hy]
    have hxs' : ∀ t < xs.length, xs.getD t 0 = f ((k + 1) + t) := by
      intro t ht
      have h1 := hxs (t + 1) (by simp; omega)
      have h2 : k + (t + 1) = k + 1 + t := by omega
      simpa [h2] using h1
    have hres := div1PlusGo_spec a ha f xs (k + 1) (pushQ (x - p.1) p.2) ((x - p.1) :: acc)
      hacc'_len hacc' hq'_len hq' hxs'
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

theorem prefixEq_div1PlusList {a L : Nat} {xs : List Int} {f : Nat → Int}
    (ha : 1 ≤ a) (hp : PrefixEq L xs f) :
    PrefixEq L (div1PlusList a xs) (Spec.divXNeg a f) := by
  have hlen := hp.1
  unfold div1PlusList
  have ha0 : a ≠ 0 := by omega
  simp only [ha0, ↓reduceIte]
  have h := div1PlusGo_spec a ha f xs 0 (List.replicate a 0, []) [] rfl (by intro i hi; omega)
    (by simp [qToList]) (by
      intro j hj
      have hna : ¬ a ≤ 0 + j := by omega
      simp only [qToList, List.reverse_nil, List.append_nil, hna, ↓reduceIte]
      rw [getD_eq_getElem_int (by simp; omega)]
      simp)
    (by intro t ht; simpa using hp.2 t (by omega))
  simpa [hlen] using h

/-! ## Section 3: Unit list, `pArr`, `altArr`, `wArr`, `invArr` list evaluators -/

def unitList (L : Nat) : List Int :=
  match L with
  | 0 => []
  | n + 1 => 1 :: List.replicate n 0

lemma prefixEq_unitList (L : Nat) : PrefixEq L (unitList L) Spec.unitSer := by
  cases L with
  | zero => exact ⟨rfl, fun i hi => by omega⟩
  | succ n =>
    refine ⟨by simp [unitList], fun i hi => ?_⟩
    cases i with
    | zero => simp [unitList, Spec.unitSer]
    | succ k =>
      simp only [unitList, Spec.unitSer, Nat.succ_ne_zero, ↓reduceIte]
      rw [getD_eq_getElem_int (by simp; omega)]
      simp

def pArrList : Nat → Nat → List Int
  | 0, L => unitList L
  | m + 1, L => div1MinusList (m + 1) (pArrList m L)

lemma prefixEq_pArrList (m L : Nat) : PrefixEq L (pArrList m L) (Spec.pArr m) := by
  induction m with
  | zero => exact prefixEq_unitList L
  | succ m ih => exact prefixEq_divXList (by omega) ih

def altArrList : Nat → Nat → List Int
  | 0, L => unitList L
  | m + 1, L => div1PlusList (m + 1) (altArrList m L)

lemma prefixEq_altArrList (m L : Nat) : PrefixEq L (altArrList m L) (Spec.altArr m) := by
  induction m with
  | zero => exact prefixEq_unitList L
  | succ m ih => exact prefixEq_div1PlusList (by omega) ih

def wArrList : Nat → Nat → List Int
  | 0, L => unitList L
  | u + 1, L => div1MinusList (2 * u + 1) (wArrList u L)

lemma prefixEq_wArrList (u L : Nat) : PrefixEq L (wArrList u L) (Spec.wArr u) := by
  induction u with
  | zero => exact prefixEq_unitList L
  | succ u ih => exact prefixEq_divXList (by omega) ih

def invArrList : Nat → Nat → List Int
  | 0, L => unitList L
  | l + 1, L => div1MinusList (2 * (l + 1)) (invArrList l L)

lemma prefixEq_invArrList (l L : Nat) : PrefixEq L (invArrList l L) (Spec.invArr l) := by
  induction l with
  | zero => exact prefixEq_unitList L
  | succ l ih => exact prefixEq_divXList (by omega) ih

/-! ## Section 4: Strict linear-access convolution, list addition, and shifting -/

/-- Force every node and integer of a `List Int` to depth-0 constructors before continuing,
preventing call-by-name re-evaluation when a list is consumed multiple times in the kernel. -/
def strictList : List Int → {α : Type*} → (List Int → α) → α
  | [], _, k => k []
  | x :: tl, _, k => strictInt x fun x' => strictList tl fun tl' => k (x' :: tl')

lemma strictList_eq (xs : List Int) {α : Type*} (k : List Int → α) :
    strictList xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x tl ih =>
    unfold strictList
    rw [strictInt_eq, ih]

def strictList2 : List (List Int) → {α : Type*} → (List (List Int) → α) → α
  | [], _, k => k []
  | xs :: tl, _, k => strictList xs fun xs' => strictList2 tl fun tl' => k (xs' :: tl')

lemma strictList2_eq (xss : List (List Int)) {α : Type*} (k : List (List Int) → α) :
    strictList2 xss k = k xss := by
  induction xss generalizing k with
  | nil => rfl
  | cons xs tl ih =>
    unfold strictList2
    rw [strictList_eq, ih]

def dotStrict : List Int → List Int → Int → Int
  | x :: xs, y :: ys, acc => strictInt (acc + x * y) fun a => dotStrict xs ys a
  | _, _, acc => acc

lemma dotStrict_eq : ∀ (xs ys : List Int) (acc : Int),
    dotStrict xs ys acc = acc + ((List.range (min xs.length ys.length)).map
      (fun j => xs.getD j 0 * ys.getD j 0)).sum
  | [], ys, acc => by simp [dotStrict]
  | _ :: _, [], acc => by simp [dotStrict]
  | x :: xs, y :: ys, acc => by
    unfold dotStrict
    rw [strictInt_eq, dotStrict_eq xs ys (acc + x * y)]
    have hmin : min (x :: xs).length (y :: ys).length = min xs.length ys.length + 1 := by
      simp [Nat.succ_min_succ]
    rw [hmin, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [List.getD_cons_zero]
    have hmap :
        (List.range (min xs.length ys.length)).map
          ((fun j => (x :: xs).getD j 0 * (y :: ys).getD j 0) ∘ Nat.succ) =
        (List.range (min xs.length ys.length)).map (fun j => xs.getD j 0 * ys.getD j 0) := by
      apply List.map_congr_left
      intro j _
      simp
    rw [hmap]
    ring

def convListGo (ys : List Int) : List Int → List Int → List Int → List Int
  | [], _, acc => acc.reverse
  | x :: xs, revF, acc =>
    let revF' := x :: revF
    strictInt (dotStrict revF' ys 0) fun v => convListGo ys xs revF' (v :: acc)

def convList (xs ys : List Int) : List Int :=
  strictList ys fun ys' => convListGo ys' xs [] []

lemma conv_rev_eq (f g : Nat → Int) (n : Nat) :
    ((List.range (n + 1)).map (fun j => f (n - j) * g j)).sum = Spec.conv f g n := by
  unfold Spec.conv
  have hrev := List.sum_reverse ((List.range (n + 1)).map (fun i => f i * g (n - i)))
  rw [← hrev, ← List.map_reverse]
  have hrr : (List.range (n + 1)).reverse = (List.range (n + 1)).map (fun j => n - j) := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_reverse, List.length_range] at hj1
      rw [List.getElem_reverse, List.getElem_map, List.getElem_range, List.getElem_range]
      simp
  rw [hrr, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  simp only [Function.comp_apply]
  have : n - (n - j) = j := by omega
  rw [this]

private lemma convListGo_spec {L : Nat} {ys : List Int} {f g : Nat → Int}
    (hy : PrefixEq L ys g) :
    ∀ (xs : List Int) (k : Nat) (revF acc : List Int),
      k + xs.length = L →
      acc.length = k →
      (∀ i < k, acc.reverse.getD i 0 = Spec.conv f g i) →
      revF.length = k →
      (∀ j < k, revF.getD j 0 = f (k - 1 - j)) →
      (∀ t < xs.length, xs.getD t 0 = f (k + t)) →
      PrefixEq L (convListGo ys xs revF acc) (Spec.conv f g)
  | [], k, _, acc, hkL, hacc_len, hacc, _, _, _ => by
    unfold convListGo
    have hkEq : k = L := by simp at hkL; exact hkL
    refine ⟨by simp [hacc_len, hkEq], fun i hi => hacc i (by omega)⟩
  | x :: xs, k, revF, acc, hkL, hacc_len, hacc, hrev_len, hrev, hxs => by
    unfold convListGo
    rw [strictInt_eq]
    have hx : x = f k := by simpa using hxs 0 (by simp)
    have hrev'_len : (x :: revF).length = k + 1 := by simp [hrev_len]
    have hrev' : ∀ j < k + 1, (x :: revF).getD j 0 = f (k - j) := by
      intro j hj
      cases j with
      | zero => simpa using hx
      | succ j =>
        simp only [List.getD_cons_succ]
        rw [hrev j (by omega)]
        congr 1; omega
    have hdot : dotStrict (x :: revF) ys 0 = Spec.conv f g k := by
      rw [dotStrict_eq, zero_add]
      have hmin : min (x :: revF).length ys.length = k + 1 := by
        rw [hrev'_len, hy.1]
        have : k + 1 ≤ L := by simp at hkL; omega
        exact Nat.min_eq_left this
      rw [hmin, ← conv_rev_eq f g k]
      congr 1
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      rw [hrev' j hj, hy.2 j (by simp at hkL; omega)]
    have hacc'_len : (dotStrict (x :: revF) ys 0 :: acc).length = k + 1 := by simp [hacc_len]
    have hacc' : ∀ i < k + 1, (dotStrict (x :: revF) ys 0 :: acc).reverse.getD i 0 = Spec.conv f g i := by
      intro i hi
      rw [List.reverse_cons]
      by_cases hik : i < k
      · have h1 : i < acc.reverse.length := by simp [hacc_len, hik]
        rw [getD_eq_getElem_int (by simp [hacc_len]; omega), List.getElem_append_left h1,
          ← getD_eq_getElem_int h1]
        exact hacc i hik
      · have hieq : i = k := by omega
        rw [hieq]
        have hlen : acc.reverse.length = k := by simp [hacc_len]
        rw [getD_eq_getElem_int (by simp [hlen]), List.getElem_append_right (by omega)]
        simp [hlen, hdot]
    have hxs' : ∀ t < xs.length, xs.getD t 0 = f ((k + 1) + t) := by
      intro t ht
      have h1 := hxs (t + 1) (by simp; omega)
      have h2 : k + (t + 1) = k + 1 + t := by omega
      simpa [h2] using h1
    exact convListGo_spec hy xs (k + 1) (x :: revF) (dotStrict (x :: revF) ys 0 :: acc)
      (by simp at hkL; omega) hacc'_len hacc' hrev'_len
      (fun j hj => by rw [hrev' j hj, Nat.add_sub_cancel]) hxs'

theorem prefixEq_convList {L : Nat} {xs ys : List Int} {f g : Nat → Int}
    (hx : PrefixEq L xs f) (hy : PrefixEq L ys g) :
    PrefixEq L (convList xs ys) (Spec.conv f g) := by
  unfold convList
  rw [strictList_eq]
  exact convListGo_spec hy xs 0 [] [] (by rw [hx.1]; omega) rfl (fun i hi => by omega) rfl
    (fun j hj => by omega) (fun t ht => by simpa using hx.2 t (by rw [← hx.1]; exact ht))

def addListStrict : List Int → List Int → List Int
  | x :: xs, y :: ys => strictInt (x + y) fun v => v :: addListStrict xs ys
  | _, _ => []

lemma prefixEq_addListStrict {L : Nat} {xs ys : List Int} {f g : Nat → Int}
    (hx : PrefixEq L xs f) (hy : PrefixEq L ys g) :
    PrefixEq L (addListStrict xs ys) (fun n => f n + g n) := by
  induction L generalizing xs ys f g with
  | zero =>
    have h1 : xs = [] := List.eq_nil_of_length_eq_zero hx.1
    subst h1; exact ⟨rfl, fun i hi => by omega⟩
  | succ L ih =>
    cases xs with
    | nil => have h1 := hx.1; simp at h1
    | cons x xs =>
      cases ys with
      | nil => have h1 := hy.1; simp at h1
      | cons y ys =>
        unfold addListStrict
        rw [strictInt_eq]
        have hx' : PrefixEq L xs (fun n => f (n + 1)) :=
          ⟨by have := hx.1; simp at this; omega,
           fun i hi => by simpa using hx.2 (i + 1) (by omega)⟩
        have hy' : PrefixEq L ys (fun n => g (n + 1)) :=
          ⟨by have := hy.1; simp at this; omega,
           fun i hi => by simpa using hy.2 (i + 1) (by omega)⟩
        have hrec := ih hx' hy'
        refine ⟨by simp [hrec.1], fun i hi => ?_⟩
        cases i with
        | zero =>
          have h0x := hx.2 0 (by omega)
          have h0y := hy.2 0 (by omega)
          simp at h0x h0y ⊢
          rw [h0x, h0y]
        | succ k =>
          simpa using hrec.2 k (by omega)

def shiftList (L d : Nat) (xs : List Int) : List Int :=
  if L ≤ d then List.replicate L 0
  else List.replicate d 0 ++ xs.take (L - d)

lemma prefixEq_shiftList {L d : Nat} {xs : List Int} {f : Nat → Int}
    (hx : PrefixEq L xs f) :
    PrefixEq L (shiftList L d xs) (fun n => if d ≤ n then f (n - d) else 0) := by
  unfold shiftList
  by_cases hLd : L ≤ d
  · simp only [hLd, ↓reduceIte]
    refine ⟨by simp, fun i hi => ?_⟩
    dsimp only
    simp only [show ¬ d ≤ i by omega, ↓reduceIte]
    rw [getD_eq_getElem_int (by simp; omega)]
    simp
  · simp only [hLd, ↓reduceIte]
    have hlen : (List.replicate d 0 ++ xs.take (L - d)).length = L := by
      rw [List.length_append, List.length_replicate, List.length_take, hx.1]; omega
    refine ⟨hlen, fun i hi => ?_⟩
    dsimp only
    by_cases hid : i < d
    · simp only [show ¬ d ≤ i by omega, ↓reduceIte]
      rw [getD_eq_getElem_int (by omega), List.getElem_append_left (by simp; omega)]
      simp
    · simp only [show d ≤ i by omega, ↓reduceIte]
      rw [getD_eq_getElem_int (by omega), List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate, List.getElem_take]
      rw [← getD_eq_getElem_int (by rw [hx.1]; omega)]
      exact hx.2 (i - d) (by omega)

/-! ## Section 5: `lArr` (total parts), `cArr` (first column), and `rArr` (first row) evaluators -/

def tauList (L : Nat) : List Int := (List.range L).map (fun j => (Spec.tauL j : Int))

lemma prefixEq_tauList (L : Nat) : PrefixEq L (tauList L) (fun j => (Spec.tauL j : Int)) := by
  refine ⟨by simp [tauList], fun i hi => ?_⟩
  rw [getD_eq_getElem_int (by simp [tauList]; omega)]
  simp [tauList]

lemma lArr_eq_conv {M s : Nat} (hs : s ≤ M) :
    Spec.lArr s = Spec.conv (fun j => (Spec.tauL j : Int)) (Spec.pArr M) s := by
  unfold Spec.lArr Spec.conv
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  have h0 : Spec.tauL 0 = 0 := rfl
  simp only [h0, Nat.cast_zero, zero_mul, zero_add]
  have hrr : List.range' 1 s = (List.range s).map Nat.succ := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_range'] at hi1
      rw [List.getElem_range', List.getElem_map, List.getElem_range]
      omega
  rw [hrr, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  simp only [Function.comp_apply, Nat.succ_eq_add_one]
  congr 1
  rw [pArr_eq_diag (show s - (j + 1) ≤ s by omega), pArr_eq_diag (show s - (j + 1) ≤ M by omega)]

def doddList (L : Nat) : List Int := (List.range L).map (fun j => (Spec.doddL j : Int))

lemma prefixEq_doddList (L : Nat) : PrefixEq L (doddList L) (fun j => (Spec.doddL j : Int)) := by
  refine ⟨by simp [doddList], fun i hi => ?_⟩
  rw [getD_eq_getElem_int (by simp [doddList]; omega)]
  simp [doddList]

def pEvenFn (M n : Nat) : Int := if n % 2 = 0 then Spec.pArr M (n / 2) else 0

def interleaveZero : List Int → List Int
  | [] => []
  | x :: xs => x :: 0 :: interleaveZero xs

lemma interleaveZero_length (xs : List Int) : (interleaveZero xs).length = 2 * xs.length := by
  induction xs with
  | nil => simp [interleaveZero]
  | cons x xs ih => simp [interleaveZero, ih]; omega

lemma interleaveZero_getD (xs : List Int) : ∀ i < 2 * xs.length,
    (interleaveZero xs).getD i 0 = if i % 2 = 0 then xs.getD (i / 2) 0 else 0 := by
  induction xs with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi
    unfold interleaveZero
    match i with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      simp only [List.getD_cons_succ]
      have hk : k < 2 * xs.length := by simp at hi; omega
      rw [ih k hk]
      have hmod : (k + 2) % 2 = k % 2 := by omega
      have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
      rw [hmod, hdiv]
      split_ifs <;> rfl

lemma prefixEq_interleaveZero {M K : Nat} {pL : List Int} (hp : PrefixEq (M + 1) pL (Spec.pArr M))
    (hK : K ≤ M + 1) :
    PrefixEq (2 * K) (interleaveZero (pL.take K)) (pEvenFn M) := by
  have htk : (pL.take K).length = K := by rw [List.length_take, hp.1]; omega
  refine ⟨by rw [interleaveZero_length, htk], fun i hi => ?_⟩
  rw [interleaveZero_getD _ i (by rw [htk]; exact hi)]
  unfold pEvenFn
  split_ifs
  · have hlt : i / 2 < (pL.take K).length := by omega
    rw [getD_eq_getElem_int hlt, List.getElem_take, ← getD_eq_getElem_int (by rw [hp.1]; omega)]
    exact hp.2 (i / 2) (by omega)
  · rfl

private lemma list_sum_eq_zero_of_forall {α : Type*} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, h x (by simp), zero_add]
    exact ih (fun y hy => h y (by simp [hy]))

lemma cArr_eq_conv {M c : Nat} (hc : c ≤ 2 * M + 1) :
    Spec.cArr c = Spec.conv (pEvenFn M) (fun j => (Spec.doddL j : Int)) c := by
  unfold Spec.cArr Spec.conv
  have hsum_even : ∀ n : Nat, ∀ g : Nat → Int, (∀ i, i % 2 = 1 → g i = 0) →
      ((List.range (n + 1)).map g).sum = ((List.range (n / 2 + 1)).map (fun s => g (2 * s))).sum := by
    intro n g hodd
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, ih]
      by_cases hpar : (n + 1) % 2 = 0
      · have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
        have h2 : 2 * (n / 2 + 1) = n + 1 := by omega
        conv_rhs =>
          rw [hdiv, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero, h2]
      · have hdiv : (n + 1) / 2 = n / 2 := by omega
        rw [hdiv, hodd (n + 1) (by omega), add_zero]
  rw [hsum_even c (fun i => pEvenFn M i * (Spec.doddL (c - i) : Int))
    (fun i hi => by simp [pEvenFn, show ¬ i % 2 = 0 by omega])]
  by_cases hc0 : c % 2 = 0
  · have hdiv : (c + 1) / 2 = c / 2 := by omega
    rw [hdiv, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    have hzero : Spec.doddL (c - 2 * (c / 2)) = 0 := by
      rw [show c - 2 * (c / 2) = 0 by omega]; rfl
    rw [hzero, Nat.cast_zero, mul_zero, add_zero]
    congr 1
    apply List.map_congr_left
    intro s hs
    rw [List.mem_range] at hs
    simp only [pEvenFn, show (2 * s) % 2 = 0 by omega, ↓reduceIte, show 2 * s / 2 = s by omega]
    rw [pArr_eq_diag (show s ≤ M by omega)]
  · have hdiv : (c + 1) / 2 = c / 2 + 1 := by omega
    rw [hdiv]
    congr 1
    apply List.map_congr_left
    intro s hs
    rw [List.mem_range] at hs
    simp only [pEvenFn, show (2 * s) % 2 = 0 by omega, ↓reduceIte, show 2 * s / 2 = s by omega]
    rw [pArr_eq_diag (show s ≤ M by omega)]

/-! ### Memoized `sArr` and `rArr` up to `L = 50` (`c ≤ 49`) -/

/-- Strictly linear accumulator builder for `[invArrList 0 L, ..., invArrList k L]`. -/
def buildInvTableGo (L : Nat) : Nat → Nat → List Int → List (List Int) → List (List Int)
  | 0, _, _, acc => acc.reverse
  | rem + 1, nextL, cur, acc =>
    strictList (div1MinusList (2 * nextL) cur) fun nxt =>
      buildInvTableGo L rem (nextL + 1) nxt (nxt :: acc)

def buildInvTable (k L : Nat) : List (List Int) :=
  strictList (unitList L) fun row0 => buildInvTableGo L k 1 row0 [row0]

private lemma buildInvTableGo_spec (L : Nat) :
    ∀ (rem nextL : Nat) (cur : List Int) (acc : List (List Int)),
      1 ≤ nextL →
      cur = invArrList (nextL - 1) L →
      acc.length = nextL →
      (∀ l < nextL, acc.reverse.getD l [] = invArrList l L) →
      (buildInvTableGo L rem nextL cur acc).length = nextL + rem ∧
      ∀ l < nextL + rem, (buildInvTableGo L rem nextL cur acc).getD l [] = invArrList l L
  | 0, nextL, _, acc, _, _, hlen, hget => by
    unfold buildInvTableGo
    exact ⟨by simp [hlen], hget⟩
  | rem + 1, nextL, cur, acc, hnl, hcur, hlen, hget => by
    unfold buildInvTableGo
    rw [strictList_eq]
    have hnxt : div1MinusList (2 * nextL) cur = invArrList nextL L := by
      obtain ⟨m, rfl⟩ : ∃ m, nextL = m + 1 := ⟨nextL - 1, by omega⟩
      rw [hcur]
      simp [invArrList]
    have hacc_len : (div1MinusList (2 * nextL) cur :: acc).length = nextL + 1 := by simp [hlen]
    have hacc_get : ∀ l < nextL + 1,
        (div1MinusList (2 * nextL) cur :: acc).reverse.getD l [] = invArrList l L := by
      intro l hl
      rw [List.reverse_cons]
      by_cases hlt : l < nextL
      · have h1 : l < acc.reverse.length := by simp [hlen, hlt]
        rw [getD_eq_getElem' (by simp [hlen]; omega), List.getElem_append_left h1,
          ← getD_eq_getElem' h1]
        exact hget l hlt
      · have heq : l = nextL := by omega
        rw [heq]
        have hrlen : acc.reverse.length = nextL := by simp [hlen]
        rw [getD_eq_getElem' (by simp [hrlen]), List.getElem_append_right (by omega)]
        simp [hrlen, hnxt]
    have hrec := buildInvTableGo_spec L rem (nextL + 1) (div1MinusList (2 * nextL) cur)
      (div1MinusList (2 * nextL) cur :: acc) (by omega) (by simpa using hnxt) hacc_len hacc_get
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

lemma buildInvTable_spec (k L : Nat) :
    (buildInvTable k L).length = k + 1 ∧
      ∀ l ≤ k, (buildInvTable k L).getD l [] = invArrList l L := by
  unfold buildInvTable
  rw [strictList_eq]
  have h := buildInvTableGo_spec L k 1 (unitList L) [unitList L] le_rfl rfl rfl (by
    intro l hl
    have hl0 : l = 0 := by omega
    subst hl0; rfl)
  exact ⟨by omega, fun l hl => h.2 l (by omega)⟩

/-- Linear walk over `invT` computing `sArr u e` on `[0, L)`. -/
def sArrListWalk (L u e : Nat) : Nat → List (List Int) → List Int → List Int
  | _, [], acc => acc
  | l, row :: rows, acc =>
    if 2 * u * l < L then
      let acc' := if l % 2 = e then addListStrict acc (shiftList L (2 * u * l) row) else acc
      sArrListWalk L u e (l + 1) rows acc'
    else acc

def sArrList (invT : List (List Int)) (L u e : Nat) : List Int :=
  sArrListWalk L u e 0 invT (List.replicate L 0)

private lemma sArrListWalk_spec {L u e : Nat} (hu : 1 ≤ u) :
    ∀ (l : Nat) (rows : List (List Int)) (acc : List Int) (f : Nat → Int),
      (∀ j < rows.length, PrefixEq L (rows.getD j []) (Spec.invArr (l + j))) →
      PrefixEq L acc f →
      PrefixEq L (sArrListWalk L u e l rows acc)
        (fun n => f n + ((List.range' l rows.length).map (fun m =>
          if m % 2 = e ∧ 2 * u * m ≤ n then Spec.invArr m (n - 2 * u * m) else 0)).sum)
  | l, [], acc, f, _, hacc => by
    unfold sArrListWalk
    refine ⟨hacc.1, fun i hi => by rw [hacc.2 i hi]; simp⟩
  | l, row :: rows, acc, f, hrows, hacc => by
    unfold sArrListWalk
    by_cases hlt : 2 * u * l < L
    · simp only [hlt, ↓reduceIte]
      have hrow : PrefixEq L row (Spec.invArr l) := by
        simpa using hrows 0 (by simp)
      have hrows' : ∀ j < rows.length, PrefixEq L (rows.getD j []) (Spec.invArr ((l + 1) + j)) := by
        intro j hj
        have h1 := hrows (j + 1) (by simp; omega)
        have h2 : l + (j + 1) = (l + 1) + j := by omega
        simpa [h2] using h1
      by_cases hpar : l % 2 = e
      · simp only [hpar, ↓reduceIte]
        have hsh := prefixEq_shiftList (d := 2 * u * l) hrow
        have hadd := prefixEq_addListStrict hacc hsh
        have hrec := sArrListWalk_spec (e := e) hu (l + 1) rows _ _ hrows' hadd
        refine ⟨hrec.1, fun i hi => ?_⟩
        rw [hrec.2 i hi]
        dsimp only
        rw [List.length_cons, List.range'_succ, List.map_cons, List.sum_cons]
        by_cases hle : 2 * u * l ≤ i
        · simp only [hle, hpar, and_self, ↓reduceIte]; ring
        · simp only [hle, and_false, ↓reduceIte]; ring
      · simp only [hpar, ↓reduceIte]
        have hrec := sArrListWalk_spec (e := e) hu (l + 1) rows acc f hrows' hacc
        refine ⟨hrec.1, fun i hi => ?_⟩
        rw [hrec.2 i hi]
        dsimp only
        rw [List.length_cons, List.range'_succ, List.map_cons, List.sum_cons]
        simp only [hpar, false_and, ↓reduceIte]; ring
    · simp only [hlt, ↓reduceIte]
      refine ⟨hacc.1, fun i hi => ?_⟩
      rw [hacc.2 i hi]
      dsimp only
      have ht : ((List.range' l (row :: rows).length).map (fun m =>
          if m % 2 = e ∧ 2 * u * m ≤ i then Spec.invArr m (i - 2 * u * m) else 0)).sum = 0 := by
        refine list_sum_eq_zero_of_forall _ _ fun m hm => ?_
        have hlm : l ≤ m := by
          rw [List.mem_range'] at hm; rcases hm with ⟨k, _, rfl⟩; omega
        have hno' : ¬ (m % 2 = e ∧ 2 * u * m ≤ i) := by
          intro hc
          have hmul : 2 * u * l ≤ 2 * u * m := Nat.mul_le_mul_left _ hlm
          omega
        simp only [hno', ↓reduceIte]
      rw [ht, add_zero]

lemma prefixEq_sArrList {invT : List (List Int)} {L u e : Nat} (hu : 1 ≤ u)
    (hlen : L / 2 + 1 ≤ invT.length)
    (hinv : ∀ l < invT.length, PrefixEq L (invT.getD l []) (Spec.invArr l)) :
    PrefixEq L (sArrList invT L u e) (Spec.sArr u e) := by
  have h0 : PrefixEq L (List.replicate L 0) (fun _ => 0) :=
    ⟨by simp, fun i hi => by rw [getD_eq_getElem_int (by simp; omega)]; simp⟩
  have h := sArrListWalk_spec (L := L) (u := u) (e := e) hu 0 invT (List.replicate L 0) (fun _ => 0)
    (fun j hj => by simpa using hinv j hj) h0
  refine ⟨h.1, fun i hi => ?_⟩
  unfold sArrList
  rw [h.2 i hi]
  dsimp only
  rw [zero_add]
  unfold Spec.sArr
  set F : Nat → Int := fun l => if l % 2 = e ∧ 2 * u * l ≤ i then Spec.invArr l (i - 2 * u * l) else 0
  have hzero : ∀ l, L / 2 < l → F l = 0 := by
    intro l hl
    unfold F
    have hno : ¬ (l % 2 = e ∧ 2 * u * l ≤ i) := by
      intro hc
      have hmul : 2 * 1 * l ≤ 2 * u * l := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hu)
      omega
    simp only [hno, ↓reduceIte]
  have hrr : List.range' 0 invT.length = List.range invT.length := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2; simp
  rw [hrr]
  by_cases hle : i + 1 ≤ invT.length
  · have hsp : List.range invT.length = List.range (i + 1) ++
        List.range' (i + 1) (invT.length - (i + 1)) := by
      apply List.ext_getElem
      · simp; omega
      · intro j hj1 hj2
        simp only [List.length_range] at hj1
        by_cases hj : j < i + 1
        · rw [List.getElem_append_left (by simp; omega), List.getElem_range, List.getElem_range]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_range, List.getElem_range']
          simp; omega
    rw [hsp, List.map_append, List.sum_append]
    have ht : ((List.range' (i + 1) (invT.length - (i + 1))).map F).sum = 0 := by
      refine list_sum_eq_zero_of_forall _ _ fun l hl => ?_
      have hli : i + 1 ≤ l := by
        rw [List.mem_range'] at hl; rcases hl with ⟨k, _, rfl⟩; omega
      unfold F
      have hno : ¬ (l % 2 = e ∧ 2 * u * l ≤ i) := by
        intro hc
        have hmul : 2 * 1 * l ≤ 2 * u * l :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hu)
        omega
      simp only [hno, ↓reduceIte]
    rw [ht, add_zero]
  · have hsp : List.range (i + 1) = List.range invT.length ++
        List.range' invT.length (i + 1 - invT.length) := by
      apply List.ext_getElem
      · simp; omega
      · intro j hj1 hj2
        simp only [List.length_range] at hj1
        by_cases hj : j < invT.length
        · rw [List.getElem_append_left (by simp; omega), List.getElem_range, List.getElem_range]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_range, List.getElem_range']
          simp; omega
    rw [hsp, List.map_append, List.sum_append]
    have ht : ((List.range' invT.length (i + 1 - invT.length)).map F).sum = 0 := by
      refine list_sum_eq_zero_of_forall _ _ fun l hl => ?_
      rw [List.mem_range'] at hl; rcases hl with ⟨k, _, rfl⟩
      exact hzero _ (by omega)
    rw [ht, add_zero]

def rArrListLoop (invT : List (List Int)) (L ε uMax : Nat) :
    Nat → List Int → List Int → List Int
  | 0, _, acc => acc
  | rem + 1, wPrev, acc =>
    let u := uMax - rem
    strictList (div1MinusList (2 * u - 1) wPrev) fun wCur =>
      let c0 := convList wCur (sArrList invT L u ε)
      let c1 := convList wCur (sArrList invT L u (1 - ε))
      let term := addListStrict (shiftList L (2 * u - 1) c0) (shiftList L (2 * u) c1)
      strictList (addListStrict acc term) fun acc' =>
        rArrListLoop invT L ε uMax rem wCur acc'

def rArrList (L ε : Nat) : List Int :=
  strictList2 (buildInvTable (L / 2) L) fun invT =>
    let uMax := (L + 1) / 2
    rArrListLoop invT L ε uMax uMax (unitList L) (List.replicate L 0)

private lemma rArrListLoop_spec {invT : List (List Int)} {L ε uMax : Nat}
    (hlen : L / 2 + 1 ≤ invT.length)
    (hinv : ∀ l < invT.length, PrefixEq L (invT.getD l []) (Spec.invArr l)) :
    ∀ (rem : Nat), rem ≤ uMax → ∀ (wPrev acc : List Int) (f : Nat → Int),
      PrefixEq L wPrev (Spec.wArr (uMax - rem)) →
      PrefixEq L acc f →
      PrefixEq L (rArrListLoop invT L ε uMax rem wPrev acc)
        (fun c => f c + ((List.range' (uMax - rem + 1) rem).map (fun u =>
          (if 2 * u - 1 ≤ c then Spec.conv (Spec.wArr u) (Spec.sArr u ε) (c - (2 * u - 1)) else 0) +
          (if 2 * u ≤ c then Spec.conv (Spec.wArr u) (Spec.sArr u (1 - ε)) (c - 2 * u) else 0))).sum)
  | 0, _, _, acc, f, _, hacc => by
    unfold rArrListLoop
    refine ⟨hacc.1, fun i hi => by rw [hacc.2 i hi]; simp⟩
  | rem + 1, hrem, wPrev, acc, f, hw, hacc => by
    unfold rArrListLoop
    rw [strictList_eq, strictList_eq]
    set u := uMax - rem
    have hu_eq : u = (uMax - (rem + 1)) + 1 := by omega
    have hu1 : 1 ≤ u := by omega
    have hw_next : PrefixEq L (div1MinusList (2 * u - 1) wPrev) (Spec.wArr u) := by
      rw [hu_eq]
      have h2 : 2 * ((uMax - (rem + 1)) + 1) - 1 = 2 * (uMax - (rem + 1)) + 1 := by omega
      rw [h2]
      exact prefixEq_divXList (by omega) hw
    have hc0 := prefixEq_convList hw_next (prefixEq_sArrList (e := ε) hu1 hlen hinv)
    have hc1 := prefixEq_convList hw_next (prefixEq_sArrList (e := 1 - ε) hu1 hlen hinv)
    have hterm := prefixEq_addListStrict
      (prefixEq_shiftList (d := 2 * u - 1) hc0)
      (prefixEq_shiftList (d := 2 * u) hc1)
    have hacc' := prefixEq_addListStrict hacc hterm
    have hrec := rArrListLoop_spec (ε := ε) hlen hinv rem (by omega) _ _ _ hw_next hacc'
    refine ⟨hrec.1, fun c hc => ?_⟩
    rw [hrec.2 c hc]
    dsimp only
    have hr : List.range' (uMax - (rem + 1) + 1) (rem + 1) = u :: List.range' (uMax - rem + 1) rem := by
      rw [List.range'_succ]
      have h1 : uMax - (rem + 1) + 1 = u := by omega
      rw [h1]
    rw [hr, List.map_cons, List.sum_cons]
    ring

lemma prefixEq_rArrList (L ε : Nat) : PrefixEq L (rArrList L ε) (Spec.rArr ε) := by
  unfold rArrList
  rw [strictList2_eq]
  have hinvT := buildInvTable_spec (L / 2) L
  have hlen : L / 2 + 1 ≤ (buildInvTable (L / 2) L).length := by omega
  have hinv : ∀ l < (buildInvTable (L / 2) L).length,
      PrefixEq L ((buildInvTable (L / 2) L).getD l []) (Spec.invArr l) := by
    intro l hl
    rw [hinvT.2 l (by omega)]
    exact prefixEq_invArrList l L
  have h0 : PrefixEq L (List.replicate L 0) (fun _ => 0) :=
    ⟨by simp, fun i hi => by rw [getD_eq_getElem_int (by simp; omega)]; simp⟩
  have hw0 : PrefixEq L (unitList L) (Spec.wArr ((L + 1) / 2 - (L + 1) / 2)) := by
    rw [Nat.sub_self]; exact prefixEq_unitList L
  have h := rArrListLoop_spec (ε := ε) (uMax := (L + 1) / 2) hlen hinv ((L + 1) / 2) le_rfl _ _ _ hw0 h0
  refine ⟨h.1, fun c hc => ?_⟩
  rw [h.2 c hc]
  dsimp only
  rw [Nat.sub_self, Nat.zero_add, zero_add]
  unfold Spec.rArr
  set F : Nat → Int := fun u =>
    (if 2 * u - 1 ≤ c then Spec.conv (Spec.wArr u) (Spec.sArr u ε) (c - (2 * u - 1)) else 0) +
    (if 2 * u ≤ c then Spec.conv (Spec.wArr u) (Spec.sArr u (1 - ε)) (c - 2 * u) else 0)
  have hzero : ∀ u, (L + 1) / 2 < u → F u = 0 := by
    intro u hu
    have h1 : ¬ 2 * u - 1 ≤ c := by omega
    have h2 : ¬ 2 * u ≤ c := by omega
    simp only [F, h1, h2, ↓reduceIte, add_zero]
  have hzero_c : ∀ u, c < u → F u = 0 := by
    intro u hu
    have h1 : ¬ 2 * u - 1 ≤ c := by omega
    have h2 : ¬ 2 * u ≤ c := by omega
    simp only [F, h1, h2, ↓reduceIte, add_zero]
  by_cases hle : (L + 1) / 2 ≤ c
  · have hsp : List.range' 1 c = List.range' 1 ((L + 1) / 2) ++
        List.range' ((L + 1) / 2 + 1) (c - (L + 1) / 2) := by
      apply List.ext_getElem
      · simp; omega
      · intro j hj1 hj2
        simp only [List.length_range'] at hj1
        by_cases hj : j < (L + 1) / 2
        · rw [List.getElem_append_left (by simp; omega), List.getElem_range', List.getElem_range']
        · rw [List.getElem_append_right (by simp; omega), List.getElem_range', List.getElem_range']
          simp; omega
    rw [hsp, List.map_append, List.sum_append]
    have ht : ((List.range' ((L + 1) / 2 + 1) (c - (L + 1) / 2)).map F).sum = 0 := by
      refine list_sum_eq_zero_of_forall _ _ fun u hu => ?_
      rw [List.mem_range'] at hu; rcases hu with ⟨k, _, rfl⟩
      exact hzero _ (by omega)
    rw [ht, add_zero]
  · have hsp : List.range' 1 ((L + 1) / 2) = List.range' 1 c ++
        List.range' (c + 1) ((L + 1) / 2 - c) := by
      apply List.ext_getElem
      · simp; omega
      · intro j hj1 hj2
        simp only [List.length_range'] at hj1
        by_cases hj : j < c
        · rw [List.getElem_append_left (by simp; omega), List.getElem_range', List.getElem_range']
        · rw [List.getElem_append_right (by simp; omega), List.getElem_range', List.getElem_range']
          simp; omega
    rw [hsp, List.map_append, List.sum_append]
    have ht : ((List.range' (c + 1) ((L + 1) / 2 - c)).map F).sum = 0 := by
      refine list_sum_eq_zero_of_forall _ _ fun u hu => ?_
      rw [List.mem_range'] at hu; rcases hu with ⟨k, _, rfl⟩
      exact hzero_c _ (by omega)
    rw [ht, add_zero]

/-! ## Section 6: Pure-kernel (`decide +kernel`) verification of all 644 endpoint bounds -/

def pList331 : List Int := pArrList 331 332
def tList331 : List Int := convList (tauList 332) pList331
def altList127 : List Int := altArrList 127 128
def cList255 : List Int := convList (interleaveZero (pList331.take 128)) (doddList 256)
def r0List49 : List Int := rArrList 50 0
def r1List49 : List Int := rArrList 50 1

lemma pList331_len : pList331.length = 332 := (prefixEq_pArrList 331 332).1
lemma tList331_len : tList331.length = 332 :=
  (prefixEq_convList (prefixEq_tauList 332) (prefixEq_pArrList 331 332)).1
lemma altList127_len : altList127.length = 128 := (prefixEq_altArrList 127 128).1
lemma cList255_len : cList255.length = 256 :=
  (prefixEq_convList (prefixEq_interleaveZero (M := 331) (K := 128) (prefixEq_pArrList 331 332) (by omega))
    (prefixEq_doddList 256)).1
lemma r0List49_len : r0List49.length = 50 := (prefixEq_rArrList 50 0).1
lemma r1List49_len : r1List49.length = 50 := (prefixEq_rArrList 50 1).1

lemma pList331_get {s : Nat} (hs : s ≤ 331) : pList331.getD s 0 = Spec.pArr s s := by
  have h := (prefixEq_pArrList 331 332).2 s (by omega)
  unfold pList331
  rw [h, pArr_eq_diag hs]

lemma tList331_get {s : Nat} (hs : s ≤ 331) : tList331.getD s 0 = Spec.lArr s := by
  have h := (prefixEq_convList (prefixEq_tauList 332) (prefixEq_pArrList 331 332)).2 s (by omega)
  unfold tList331 pList331
  rw [h, ← lArr_eq_conv hs]

lemma altList127_get {s : Nat} (hs : s ≤ 127) : altList127.getD s 0 = Spec.altArr s s := by
  have h := (prefixEq_altArrList 127 128).2 s (by omega)
  unfold altList127
  rw [h, altArr_eq_diag hs]

lemma cList255_get {c : Nat} (hc : c ≤ 255) : cList255.getD c 0 = Spec.cArr c := by
  have hp := prefixEq_interleaveZero (M := 331) (K := 128) (prefixEq_pArrList 331 332) (by omega)
  have h := (prefixEq_convList hp (prefixEq_doddList 256)).2 c (by omega)
  unfold cList255 pList331
  rw [h, ← cArr_eq_conv (M := 331) (by omega)]

lemma r0List49_get {c : Nat} (hc : c ≤ 49) : r0List49.getD c 0 = Spec.rArr 0 c :=
  (prefixEq_rArrList 50 0).2 c (by omega)

lemma r1List49_get {c : Nat} (hc : c ≤ 49) : r1List49.getD c 0 = Spec.rArr 1 c :=
  (prefixEq_rArrList 50 1).2 c (by omega)

/-- Linear checker for `5 * T(s) < s * p(s)` on `128 ≤ s ≤ 331` and
`4 * T(s) + p(s) ≤ s * p(s)` on `70 ≤ s ≤ 331`. -/
def checkCutoffsGo : Nat → List Int → List Int → Bool
  | _, [], _ => true
  | _, _, [] => true
  | s, p :: ps, t :: ts =>
    let ok5 := if 128 ≤ s then decide (5 * t < (s : Int) * p) else true
    let ok4 := if 70 ≤ s then decide (4 * t + p ≤ (s : Int) * p) else true
    ok5 && ok4 && checkCutoffsGo (s + 1) ps ts

private lemma checkCutoffsGo_spec : ∀ (k : Nat) (ps ts : List Int),
    checkCutoffsGo k ps ts = true →
    ∀ j < min ps.length ts.length,
      (128 ≤ k + j → 5 * ts.getD j 0 < ((k + j : Nat) : Int) * ps.getD j 0) ∧
      (70 ≤ k + j → 4 * ts.getD j 0 + ps.getD j 0 ≤ ((k + j : Nat) : Int) * ps.getD j 0)
  | _, [], _, _, _, hj => by simp at hj
  | _, _ :: _, [], _, _, hj => by simp at hj
  | k, p :: ps, t :: ts, h, j, hj => by
    unfold checkCutoffsGo at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨h5, h4⟩, hrest⟩
    cases j with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero]
      constructor
      · intro h128; simp only [h128, ↓reduceIte, decide_eq_true_eq] at h5; exact h5
      · intro h70; simp only [h70, ↓reduceIte, decide_eq_true_eq] at h4; exact h4
    | succ j =>
      have hmin : j < min ps.length ts.length := by simp [Nat.succ_min_succ] at hj; omega
      have ih := checkCutoffsGo_spec (k + 1) ps ts hrest j hmin
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

set_option maxHeartbeats 2000000 in
theorem checkCutoffs_valid : checkCutoffsGo 0 pList331 tList331 = true := by
  have h : (strictList pList331 fun pL => checkCutoffsGo 0 pL (convList (tauList 332) pL)) = true := by
    decide +kernel
  rwa [strictList_eq] at h

theorem check_5T_128_331 (s : Nat) (h1 : 128 ≤ s) (h2 : s ≤ 331) :
    5 * Spec.lArr s < (s : Int) * Spec.pArr s s := by
  have hspec := checkCutoffsGo_spec 0 pList331 tList331 checkCutoffs_valid s
    (by rw [pList331_len, tList331_len]; omega)
  have h5 := hspec.1 (by omega)
  simp only [Nat.zero_add] at h5
  rwa [pList331_get h2, tList331_get h2] at h5

theorem check_4T_70_331 (s : Nat) (h1 : 70 ≤ s) (h2 : s ≤ 331) :
    4 * Spec.lArr s + Spec.pArr s s ≤ (s : Int) * Spec.pArr s s := by
  have hspec := checkCutoffsGo_spec 0 pList331 tList331 checkCutoffs_valid s
    (by rw [pList331_len, tList331_len]; omega)
  have h4 := hspec.2 (by omega)
  simp only [Nat.zero_add] at h4
  rwa [pList331_get h2, tList331_get h2] at h4

/-- Linear checker for the `R`-free odd inequality (`25 ≤ s ≤ 127`) and even inequality
(`10 ≤ s ≤ 69`). -/
def checkRFreeWalk : Nat → Int → List Int → List Int → List Int → List Int → Bool
  | _, _, [], _, _, _ => true
  | _, _, _, [], _, _ => true
  | _, _, _, _, [], _ => true
  | _, _, _, _, _, [] => true
  | _, _, _, _, _, [_] => true
  | s, cPrev, p :: ps, t :: ts, a :: as, c0 :: c1 :: cs =>
    let okOdd :=
      if 25 ≤ s then decide (10 * t + 4 * c1 < (4 * (s : Int) + 3) * p + a + 4 * c0)
      else true
    let okEven :=
      if 10 ≤ s ∧ s ≤ 69 then decide (6 * t + a + 4 * cPrev ≤ (4 * (s : Int) + 1) * p + 4 * c0)
      else true
    okOdd && okEven && checkRFreeWalk (s + 1) c1 ps ts as cs

private lemma checkRFreeWalk_spec :
    ∀ (k : Nat) (cPrev : Int) (ps ts as cs : List Int),
      ps.length = as.length → ts.length = as.length → cs.length = 2 * as.length →
      checkRFreeWalk k cPrev ps ts as cs = true →
      ∀ j < as.length,
        (25 ≤ k + j →
          10 * ts.getD j 0 + 4 * cs.getD (2 * j + 1) 0 <
            (4 * ((k + j : Nat) : Int) + 3) * ps.getD j 0 + as.getD j 0 + 4 * cs.getD (2 * j) 0) ∧
        (10 ≤ k + j → k + j ≤ 69 →
          6 * ts.getD j 0 + as.getD j 0 +
            4 * (if j = 0 then cPrev else cs.getD (2 * j - 1) 0) ≤
            (4 * ((k + j : Nat) : Int) + 1) * ps.getD j 0 + 4 * cs.getD (2 * j) 0)
  | _, _, _, _, [], _, _, _, _, _, j, hj => by simp at hj
  | k, cPrev, ps, ts, a :: as, cs, hpl, htl, hcl, h, j, hj => by
    cases ps with
    | nil => simp at hpl
    | cons p ps =>
      cases ts with
      | nil => simp at htl
      | cons t ts =>
        cases cs with
        | nil => simp at hcl
        | cons c0 cs1 =>
          cases cs1 with
          | nil => simp at hcl; omega
          | cons c1 cs =>
            unfold checkRFreeWalk at h
            simp only [Bool.and_eq_true] at h
            rcases h with ⟨⟨hOdd, hEven⟩, hrest⟩
            cases j with
            | zero =>
              simp only [Nat.add_zero, Nat.mul_zero, List.getD_cons_zero, List.getD_cons_succ,
                ↓reduceIte]
              constructor
              · intro h25; simp only [h25, ↓reduceIte, decide_eq_true_eq] at hOdd; exact hOdd
              · intro h10 h69
                simp only [h10, h69, and_self, ↓reduceIte, decide_eq_true_eq] at hEven; exact hEven
            | succ j =>
              have hpl' : ps.length = as.length := by simp at hpl; exact hpl
              have htl' : ts.length = as.length := by simp at htl; exact htl
              have hcl' : cs.length = 2 * as.length := by simp at hcl; omega
              have ih := checkRFreeWalk_spec (k + 1) c1 ps ts as cs hpl' htl' hcl' hrest j
                (by simp at hj; omega)
              have hidx1 : (c0 :: c1 :: cs).getD (2 * (j + 1) + 1) 0 = cs.getD (2 * j + 1) 0 := by
                rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by omega]; rfl
              have hidx0 : (c0 :: c1 :: cs).getD (2 * (j + 1)) 0 = cs.getD (2 * j) 0 := by
                rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]; rfl
              have hidxm : (c0 :: c1 :: cs).getD (2 * (j + 1) - 1) 0 =
                  if j = 0 then c1 else cs.getD (2 * j - 1) 0 := by
                cases j with
                | zero => rfl
                | succ j' =>
                  simp only [Nat.succ_ne_zero, ↓reduceIte]
                  rw [show 2 * (j' + 1 + 1) - 1 = (2 * (j' + 1) - 1) + 1 + 1 by omega]; rfl
              rw [hidx1, hidx0, hidxm]
              simp only [List.getD_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

def pList127 : List Int := pArrList 127 128
def tList127 : List Int := convList (tauList 128) pList127
def cList255Fast : List Int := convList (interleaveZero pList127) (doddList 256)

lemma pList127_len : pList127.length = 128 := (prefixEq_pArrList 127 128).1
lemma tList127_len : tList127.length = 128 :=
  (prefixEq_convList (prefixEq_tauList 128) (prefixEq_pArrList 127 128)).1

private lemma prefixEq_interleave_pList127 :
    PrefixEq 256 (interleaveZero pList127) (pEvenFn 127) := by
  have h := prefixEq_interleaveZero (M := 127) (K := 128) (prefixEq_pArrList 127 128) le_rfl
  have htk : (pArrList 127 128).take 128 = pArrList 127 128 :=
    List.take_of_length_le (by rw [(prefixEq_pArrList 127 128).1])
  rw [htk] at h
  exact h

lemma cList255Fast_len : cList255Fast.length = 256 :=
  (prefixEq_convList prefixEq_interleave_pList127 (prefixEq_doddList 256)).1

lemma pList127_get {s : Nat} (hs : s ≤ 127) : pList127.getD s 0 = Spec.pArr s s := by
  have h := (prefixEq_pArrList 127 128).2 s (by omega)
  unfold pList127
  rw [h, pArr_eq_diag hs]

lemma tList127_get {s : Nat} (hs : s ≤ 127) : tList127.getD s 0 = Spec.lArr s := by
  have h := (prefixEq_convList (prefixEq_tauList 128) (prefixEq_pArrList 127 128)).2 s (by omega)
  unfold tList127 pList127
  rw [h, ← lArr_eq_conv hs]

lemma cList255Fast_get {c : Nat} (hc : c ≤ 255) : cList255Fast.getD c 0 = Spec.cArr c := by
  have h := (prefixEq_convList prefixEq_interleave_pList127 (prefixEq_doddList 256)).2 c (by omega)
  unfold cList255Fast
  rw [h, ← cArr_eq_conv (M := 127) (by omega)]

theorem checkRFree_valid :
    checkRFreeWalk 0 0 pList127 tList127 altList127 cList255Fast = true := by
  have h : (strictList pList127 fun pL =>
      checkRFreeWalk 0 0 pL (convList (tauList 128) pL) altList127
        (convList (interleaveZero pL) (doddList 256))) = true := by
    decide +kernel
  rwa [strictList_eq] at h

theorem check_odd_Rfree_25_127 (s : Nat) (h1 : 25 ≤ s) (h2 : s ≤ 127) :
    10 * Spec.lArr s + 4 * Spec.cArr (2 * s + 1) <
      (4 * (s : Int) + 3) * Spec.pArr s s + Spec.altArr s s + 4 * Spec.cArr (2 * s) := by
  have hspec := checkRFreeWalk_spec 0 0 pList127 tList127 altList127 cList255Fast
    (by rw [pList127_len, altList127_len])
    (by rw [tList127_len, altList127_len])
    (by rw [cList255Fast_len, altList127_len])
    checkRFree_valid s (by rw [altList127_len]; omega)
  have hodd := hspec.1 (by omega)
  simp only [Nat.zero_add] at hodd
  rwa [pList127_get h2, tList127_get h2, altList127_get h2,
    cList255Fast_get (by omega), cList255Fast_get (by omega)] at hodd

theorem check_even_Rfree_10_69 (s : Nat) (h1 : 10 ≤ s) (h2 : s ≤ 69) :
    6 * Spec.lArr s + Spec.altArr s s + 4 * Spec.cArr (2 * s - 1) ≤
      (4 * (s : Int) + 1) * Spec.pArr s s + 4 * Spec.cArr (2 * s) := by
  have hspec := checkRFreeWalk_spec 0 0 pList127 tList127 altList127 cList255Fast
    (by rw [pList127_len, altList127_len])
    (by rw [tList127_len, altList127_len])
    (by rw [cList255Fast_len, altList127_len])
    checkRFree_valid s (by rw [altList127_len]; omega)
  have heven := hspec.2 (by omega) (by omega)
  simp only [Nat.zero_add, show s ≠ 0 by omega, ↓reduceIte] at heven
  rwa [pList127_get (by omega), tList127_get (by omega), altList127_get (by omega),
    cList255Fast_get (by omega), cList255Fast_get (by omega)] at heven

/-- Linear walker checking `img01 (2s + 2) (2s + 1) < img01 (2s + 3) (2s)` for `10 ≤ s ≤ 24`
(i.e. all 15 odd complements `c ∈ {21, 23, ..., 49}`), computing each list ONCE. -/
def checkOdd49Walk : Nat → List Int → List Int → List Int → List Int → List Int → List Int → Bool
  | s, p :: ps, t :: ts, a :: as, c0 :: c1 :: cs, _ :: r01 :: r0s, r10 :: _ :: r1s =>
    let ok :=
      if 10 ≤ s then
        let lhs := c1 + r01
        let ov := (p - a) / 2
        let rhs := c0 + r10 + (((2 * (s : Int) + 3) + 1) * p - 3 * t - ov) / 2
        decide (lhs < rhs)
      else true
    ok && checkOdd49Walk (s + 1) ps ts as cs r0s r1s
  | _, _, _, _, _, _, _ => true

private lemma checkOdd49Walk_spec :
    ∀ (k : Nat) (ps ts as cs r0s r1s : List Int),
      ps.length = as.length → ts.length = as.length →
      cs.length = 2 * as.length → r0s.length = 2 * as.length → r1s.length = 2 * as.length →
      checkOdd49Walk k ps ts as cs r0s r1s = true →
      ∀ j < as.length, 10 ≤ k + j →
        cs.getD (2 * j + 1) 0 + r0s.getD (2 * j + 1) 0 <
          cs.getD (2 * j) 0 + r1s.getD (2 * j) 0 +
            (((2 * ((k + j : Nat) : Int) + 3) + 1) * ps.getD j 0 - 3 * ts.getD j 0 -
              (ps.getD j 0 - as.getD j 0) / 2) / 2
  | _, _, _, [], _, _, _, _, _, _, _, _, _, j, hj, _ => by simp at hj
  | k, ps, ts, a :: as, cs, r0s, r1s, hpl, htl, hcl, hr0l, hr1l, h, j, hj, h10 => by
    cases ps with
    | nil => simp at hpl
    | cons p ps =>
      cases ts with
      | nil => simp at htl
      | cons t ts =>
        cases cs with
        | nil => simp at hcl
        | cons c0 cs1 =>
          cases cs1 with
          | nil => simp at hcl; omega
          | cons c1 cs =>
            cases r0s with
            | nil => simp at hr0l
            | cons r00 r0s1 =>
              cases r0s1 with
              | nil => simp at hr0l; omega
              | cons r01 r0s =>
                cases r1s with
                | nil => simp at hr1l
                | cons r10 r1s1 =>
                  cases r1s1 with
                  | nil => simp at hr1l; omega
                  | cons r11 r1s =>
                    unfold checkOdd49Walk at h
                    simp only [Bool.and_eq_true] at h
                    rcases h with ⟨hok, hrest⟩
                    cases j with
                    | zero =>
                      simp only [Nat.add_zero, Nat.mul_zero, List.getD_cons_zero,
                        List.getD_cons_succ] at h10 ⊢
                      simp only [h10, ↓reduceIte, decide_eq_true_eq] at hok
                      exact hok
                    | succ j =>
                      have hpl' : ps.length = as.length := by simp at hpl; exact hpl
                      have htl' : ts.length = as.length := by simp at htl; exact htl
                      have hcl' : cs.length = 2 * as.length := by simp at hcl; omega
                      have hr0l' : r0s.length = 2 * as.length := by simp at hr0l; omega
                      have hr1l' : r1s.length = 2 * as.length := by simp at hr1l; omega
                      have ih := checkOdd49Walk_spec (k + 1) ps ts as cs r0s r1s hpl' htl' hcl'
                        hr0l' hr1l' hrest j (by simp at hj; omega) (by omega)
                      have hci1 : (c0 :: c1 :: cs).getD (2 * (j + 1) + 1) 0 = cs.getD (2 * j + 1) 0 := by
                        rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by omega]; rfl
                      have hci0 : (c0 :: c1 :: cs).getD (2 * (j + 1)) 0 = cs.getD (2 * j) 0 := by
                        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]; rfl
                      have hr0i : (r00 :: r01 :: r0s).getD (2 * (j + 1) + 1) 0 = r0s.getD (2 * j + 1) 0 := by
                        rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by omega]; rfl
                      have hr1i : (r10 :: r11 :: r1s).getD (2 * (j + 1)) 0 = r1s.getD (2 * j) 0 := by
                        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]; rfl
                      rw [hci1, hci0, hr0i, hr1i]
                      simp only [List.getD_cons_succ]
                      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

def pList24 : List Int := pArrList 24 25
def tList24 : List Int := convList (tauList 25) pList24
def altList24 : List Int := altArrList 24 25
def cList49 : List Int := convList (interleaveZero pList24) (doddList 50)

lemma pList24_len : pList24.length = 25 := (prefixEq_pArrList 24 25).1
lemma tList24_len : tList24.length = 25 :=
  (prefixEq_convList (prefixEq_tauList 25) (prefixEq_pArrList 24 25)).1
lemma altList24_len : altList24.length = 25 := (prefixEq_altArrList 24 25).1

private lemma prefixEq_interleave_pList24 :
    PrefixEq 50 (interleaveZero pList24) (pEvenFn 24) := by
  have h := prefixEq_interleaveZero (M := 24) (K := 25) (prefixEq_pArrList 24 25) le_rfl
  have htk : (pArrList 24 25).take 25 = pArrList 24 25 :=
    List.take_of_length_le (by rw [(prefixEq_pArrList 24 25).1])
  rw [htk] at h
  exact h

lemma cList49_len : cList49.length = 50 :=
  (prefixEq_convList prefixEq_interleave_pList24 (prefixEq_doddList 50)).1

lemma pList24_get {s : Nat} (hs : s ≤ 24) : pList24.getD s 0 = Spec.pArr s s := by
  have h := (prefixEq_pArrList 24 25).2 s (by omega)
  unfold pList24
  rw [h, pArr_eq_diag hs]

lemma tList24_get {s : Nat} (hs : s ≤ 24) : tList24.getD s 0 = Spec.lArr s := by
  have h := (prefixEq_convList (prefixEq_tauList 25) (prefixEq_pArrList 24 25)).2 s (by omega)
  unfold tList24 pList24
  rw [h, ← lArr_eq_conv hs]

lemma altList24_get {s : Nat} (hs : s ≤ 24) : altList24.getD s 0 = Spec.altArr s s := by
  have h := (prefixEq_altArrList 24 25).2 s (by omega)
  unfold altList24
  rw [h, altArr_eq_diag hs]

lemma cList49_get {c : Nat} (hc : c ≤ 49) : cList49.getD c 0 = Spec.cArr c := by
  have h := (prefixEq_convList prefixEq_interleave_pList24 (prefixEq_doddList 50)).2 c (by omega)
  unfold cList49
  rw [h, ← cArr_eq_conv (M := 24) (by omega)]

theorem checkOdd49_valid :
    checkOdd49Walk 0 pList24 tList24 altList24 cList49 r0List49 r1List49 = true := by
  have h : (strictList pList24 fun pL =>
      checkOdd49Walk 0 pL (convList (tauList 25) pL) altList24
        (convList (interleaveZero pL) (doddList 50)) r0List49 r1List49) = true := by
    decide +kernel
  rwa [strictList_eq] at h

theorem check_odd_img01_21_49 (c : Nat) (h1 : 21 ≤ c) (h2 : c ≤ 49) (ho : c % 2 = 1) :
    Spec.img01 (c + 1) c < Spec.img01 (c + 2) (c - 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, c = 2 * s + 1 := ⟨c / 2, by omega⟩
  have hs10 : 10 ≤ s := by omega
  have hs24 : s ≤ 24 := by omega
  have hspec := checkOdd49Walk_spec 0 pList24 tList24 altList24 cList49 r0List49 r1List49
    (by rw [pList24_len, altList24_len])
    (by rw [tList24_len, altList24_len])
    (by rw [cList49_len, altList24_len])
    (by rw [r0List49_len, altList24_len])
    (by rw [r1List49_len, altList24_len])
    checkOdd49_valid s (by rw [altList24_len]; omega) (by omega)
  simp only [Nat.zero_add] at hspec
  rw [pList24_get hs24, tList24_get hs24, altList24_get hs24,
    cList49_get (by omega), cList49_get (by omega),
    r0List49_get (by omega), r1List49_get (by omega)] at hspec
  unfold Spec.img01 Spec.oArr
  have hpar1 : (2 * s + 1 + 1) % 2 = 0 := by omega
  have hpar2 : (2 * s + 1 + 2) % 2 = 1 := by omega
  have hodd1 : ¬ (2 * s + 1) % 2 = 0 := by omega
  have hsub : 2 * s + 1 - 1 = 2 * s := by omega
  have hdiv : 2 * s / 2 = s := by omega
  simp only [hpar1, hpar2, hodd1, hsub, show (2 * s) % 2 = 0 by omega,
    show ¬ (1 : Nat) = 0 by omega, hdiv, ↓reduceIte, add_zero]
  have hcast : ((2 * s + 1 + 2 : Nat) : Int) = 2 * (s : Int) + 3 := by push_cast; ring
  rw [hcast]
  exact hspec

end OddPartHooksQuZangConjectureFails.CompDEndpointsCore
