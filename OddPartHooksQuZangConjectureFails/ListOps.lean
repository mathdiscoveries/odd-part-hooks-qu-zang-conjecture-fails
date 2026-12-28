/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.Series
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fast `O(N)` kernel list operators and exact `FPS` soundness for `OddPartHooksQuZangConjectureFails`

Implements linear-time, zero-random-indexing list operators over `Int` using
Okasaki 2-list queues (`mul1MinusList`, `div1MinusList`) together with exact
prefix and global `FPS` soundness proofs, and constructs the exact margin
numerators `marginNumsList k` with zero polynomial multiplications via
`boxFPS_ratio_d` and `boxFPS_ratio_swap`.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.ListOps

open OddPartHooksQuZangConjectureFails
open OddPartHooksQuZangConjectureFails.Core
open OddPartHooksQuZangConjectureFails.Series

/-! ## Section 1: Causal prefix equivalence `PrefixEq` -/

/-- `xs` has length `L` and agrees with `f : FPS` on every index `i < L`. -/
def PrefixEq (L : Nat) (xs : List Int) (f : FPS) : Prop :=
  xs.length = L ∧ ∀ i < L, xs.getD i 0 = f i

lemma getD_eq_getElem' {α : Type*} {xs : List α} {i : Nat} {d : α} (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  simp [List.getD, hi]

lemma getD_eq_getElem_int {xs : List Int} {i : Nat} (hi : i < xs.length) :
    xs.getD i 0 = xs[i] := by
  simp [List.getD, hi]

lemma getD_eq_zero_of_ge {xs : List Int} {i : Nat} (hi : xs.length ≤ i) :
    xs.getD i 0 = 0 := by
  simp [List.getD, Nat.not_lt.mpr hi]

lemma polyFPS_eq_of_prefixEq {L : Nat} {xs : List Int} {f : FPS}
    (hp : PrefixEq L xs f) (hvan : ∀ i, L ≤ i → f i = 0) :
    polyFPS xs = f := by
  have hlen := hp.1
  funext i
  unfold polyFPS
  by_cases hi : i < L
  · exact hp.2 i hi
  · rw [getD_eq_zero_of_ge (by omega), hvan i (by omega)]

lemma prefixEq_take {L M : Nat} {xs : List Int} {f : FPS}
    (hp : PrefixEq L xs f) (hML : M ≤ L) :
    PrefixEq M (xs.take M) f := by
  have hlen := hp.1
  refine ⟨by rw [List.length_take, hlen]; omega, fun i hi => ?_⟩
  have hi_xs : i < xs.length := by omega
  have hi_tk : i < (xs.take M).length := by rw [List.length_take, hlen]; omega
  rw [getD_eq_getElem_int hi_tk, List.getElem_take, ← getD_eq_getElem_int hi_xs]
  exact hp.2 i (by omega)

/-! ## Section 2: Strict linear `O(N)` Okasaki-queue `mul1MinusList` / `div1MinusList` -/

/-- Force an `Int` to a concrete depth-0 constructor + GMP literal before continuing. -/
def strictInt (y : Int) {α : Type*} (k : Int → α) : α :=
  match y with
  | Int.ofNat n =>
    match n with
    | 0 => k (Int.ofNat 0)
    | m + 1 => k (Int.ofNat (m + 1))
  | Int.negSucc n =>
    match n with
    | 0 => k (Int.negSucc 0)
    | m + 1 => k (Int.negSucc (m + 1))

lemma strictInt_eq (y : Int) {α : Type*} (k : Int → α) : strictInt y k = k y := by
  cases y with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl

def qToList (q : List Int × List Int) : List Int := q.1 ++ q.2.reverse

def pushQ (x : Int) (q : List Int × List Int) : List Int × List Int := (q.1, x :: q.2)

def popQ (q : List Int × List Int) : Int × (List Int × List Int) :=
  match q.1 with
  | y :: f => (y, (f, q.2))
  | [] =>
    match q.2.reverse with
    | y :: f => (y, (f, []))
    | [] => (0, ([], []))

lemma qToList_pushQ (x : Int) (q : List Int × List Int) :
    qToList (pushQ x q) = qToList q ++ [x] := by
  rcases q with ⟨f, r⟩
  simp [qToList, pushQ, List.append_assoc]

lemma qToList_popQ {q : List Int × List Int} (hne : qToList q ≠ []) :
    (popQ q).1 :: qToList (popQ q).2 = qToList q := by
  rcases q with ⟨f, r⟩
  cases f with
  | cons y fs =>
    simp [qToList, popQ]
  | nil =>
    simp only [qToList, List.nil_append] at hne ⊢
    simp only [popQ]
    cases hr : r.reverse with
    | nil => exact absurd hr hne
    | cons y fs => simp [qToList]

def mul1MinusGo (q : List Int × List Int) : List Int → List Int → List Int
  | [], acc => acc.reverse
  | x :: xs, acc =>
    let p := popQ q
    strictInt (x - p.1) fun y => mul1MinusGo (pushQ x p.2) xs (y :: acc)

def mul1MinusList (a : Nat) (xs : List Int) : List Int :=
  if a = 0 then List.replicate xs.length 0
  else mul1MinusGo (List.replicate a 0, []) xs []

def div1Minus1Go (prev : Int) : List Int → List Int → List Int
  | [], acc => acc.reverse
  | x :: xs, acc =>
    strictInt (x + prev) fun y => div1Minus1Go y xs (y :: acc)

def div1MinusGo (q : List Int × List Int) : List Int → List Int → List Int
  | [], acc => acc.reverse
  | x :: xs, acc =>
    let p := popQ q
    strictInt (x + p.1) fun y => div1MinusGo (pushQ y p.2) xs (y :: acc)

def div1MinusList (a : Nat) (xs : List Int) : List Int :=
  if a = 0 then xs
  else if a = 1 then div1Minus1Go 0 xs []
  else div1MinusGo (List.replicate a 0, []) xs []

private lemma mul1MinusGo_spec (a : Nat) (ha : 1 ≤ a) (f : FPS) :
    ∀ (xs : List Int) (k : Nat) (q : List Int × List Int) (acc : List Int),
      acc.length = k →
      (∀ i < k, acc.reverse.getD i 0 = mul1Minus a f i) →
      (qToList q).length = a →
      (∀ j < a, (qToList q).getD j 0 = if a ≤ k + j then f (k + j - a) else 0) →
      (∀ t < xs.length, xs.getD t 0 = f (k + t)) →
      PrefixEq (k + xs.length) (mul1MinusGo q xs acc) (mul1Minus a f)
  | [], k, q, acc, hacc_len, hacc, _, _, _ => by
    unfold mul1MinusGo
    refine ⟨by simp [hacc_len], fun i hi => hacc i (by omega)⟩
  | x :: xs, k, q, acc, hacc_len, hacc, hq_len, hq, hxs => by
    unfold mul1MinusGo
    rw [strictInt_eq]
    have hq_ne : qToList q ≠ [] := by
      intro he; rw [he] at hq_len; simp at hq_len; omega
    have hpop := qToList_popQ hq_ne
    set p := popQ q
    have hp1 : p.1 = if a ≤ k then f (k - a) else 0 := by
      have h0 := hq 0 (by omega)
      rw [← hpop] at h0
      simpa using h0
    have hx : x = f k := by
      have h0 := hxs 0 (by simp)
      simpa using h0
    have hy : x - p.1 = mul1Minus a f k := by
      rw [hx, hp1]; rfl
    have hq'_list : qToList (pushQ x p.2) = qToList p.2 ++ [x] := qToList_pushQ x p.2
    have hp2_len : (qToList p.2).length = a - 1 := by
      have := congrArg List.length hpop
      simp at this; omega
    have hq'_len : (qToList (pushQ x p.2)).length = a := by
      rw [hq'_list, List.length_append, hp2_len]; simp; omega
    have hacc'_len : ((x - p.1) :: acc).length = k + 1 := by simp [hacc_len]
    have hacc' : ∀ i < k + 1, ((x - p.1) :: acc).reverse.getD i 0 = mul1Minus a f i := by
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
    have hq' : ∀ j < a, (qToList (pushQ x p.2)).getD j 0 =
        if a ≤ (k + 1) + j then f ((k + 1) + j - a) else 0 := by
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
        simp [hle, hsub, hx]
    have hxs' : ∀ t < xs.length, xs.getD t 0 = f ((k + 1) + t) := by
      intro t ht
      have h1 := hxs (t + 1) (by simp; omega)
      have h2 : k + (t + 1) = k + 1 + t := by omega
      simpa [h2] using h1
    have hres := mul1MinusGo_spec a ha f xs (k + 1) (pushQ x p.2) ((x - p.1) :: acc)
      hacc'_len hacc' hq'_len hq' hxs'
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

theorem prefixEq_mul1MinusList {a L : Nat} {xs : List Int} {f : FPS}
    (ha : 1 ≤ a) (hp : PrefixEq L xs f) :
    PrefixEq L (mul1MinusList a xs) (mul1Minus a f) := by
  have hlen := hp.1
  unfold mul1MinusList
  have ha0 : a ≠ 0 := by omega
  simp only [ha0, ↓reduceIte]
  have h := mul1MinusGo_spec a ha f xs 0 (List.replicate a 0, []) [] rfl (by intro i hi; omega)
    (by simp [qToList]) (by
      intro j hj
      have hna : ¬ a ≤ 0 + j := by omega
      simp only [qToList, List.reverse_nil, List.append_nil, hna, ↓reduceIte]
      rw [getD_eq_getElem_int (by simp; omega)]
      simp)
    (by intro t ht; simpa using hp.2 t (by omega))
  simpa [hlen] using h

theorem prefixEq_foldr_mul1MinusList {L : Nat} : ∀ (S : List Nat) {xs : List Int} {f : FPS},
    (∀ a ∈ S, 1 ≤ a) → PrefixEq L xs f →
    PrefixEq L (S.foldr mul1MinusList xs) (S.foldr mul1Minus f)
  | [], _, _, _, hp => hp
  | a :: S, xs, f, hall, hp => by
    simp only [List.foldr_cons]
    exact prefixEq_mul1MinusList (hall a (by simp))
      (prefixEq_foldr_mul1MinusList S (fun b hb => hall b (List.mem_cons_of_mem a hb)) hp)

private lemma div1Minus1Go_spec (f : FPS) :
    ∀ (xs : List Int) (k : Nat) (prev : Int) (acc : List Int),
      acc.length = k →
      (∀ i < k, acc.reverse.getD i 0 = div1Minus 1 f i) →
      prev = (if 1 ≤ k then div1Minus 1 f (k - 1) else 0) →
      (∀ t < xs.length, xs.getD t 0 = f (k + t)) →
      PrefixEq (k + xs.length) (div1Minus1Go prev xs acc) (div1Minus 1 f)
  | [], k, _, acc, hacc_len, hacc, _, _ => by
    unfold div1Minus1Go
    refine ⟨by simp [hacc_len], fun i hi => hacc i (by omega)⟩
  | x :: xs, k, prev, acc, hacc_len, hacc, hprev, hxs => by
    unfold div1Minus1Go
    rw [strictInt_eq]
    have hx : x = f k := by simpa using hxs 0 (by simp)
    have hy : x + prev = div1Minus 1 f k := by
      rw [hx, hprev, ← div1Minus_eq_rec (Nat.le_refl 1) f k]
    have hacc'_len : ((x + prev) :: acc).length = k + 1 := by simp [hacc_len]
    have hacc' : ∀ i < k + 1, ((x + prev) :: acc).reverse.getD i 0 = div1Minus 1 f i := by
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
    have hxs' : ∀ t < xs.length, xs.getD t 0 = f ((k + 1) + t) := by
      intro t ht
      have h1 := hxs (t + 1) (by simp; omega)
      have h2 : k + (t + 1) = k + 1 + t := by omega
      simpa [h2] using h1
    have hres := div1Minus1Go_spec f xs (k + 1) (x + prev) ((x + prev) :: acc)
      hacc'_len hacc' (by simp [hy]) hxs'
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

private lemma div1MinusGo_spec (a : Nat) (ha : 1 ≤ a) (f : FPS) :
    ∀ (xs : List Int) (k : Nat) (q : List Int × List Int) (acc : List Int),
      acc.length = k →
      (∀ i < k, acc.reverse.getD i 0 = div1Minus a f i) →
      (qToList q).length = a →
      (∀ j < a, (qToList q).getD j 0 = if a ≤ k + j then div1Minus a f (k + j - a) else 0) →
      (∀ t < xs.length, xs.getD t 0 = f (k + t)) →
      PrefixEq (k + xs.length) (div1MinusGo q xs acc) (div1Minus a f)
  | [], k, q, acc, hacc_len, hacc, _, _, _ => by
    unfold div1MinusGo
    refine ⟨by simp [hacc_len], fun i hi => hacc i (by omega)⟩
  | x :: xs, k, q, acc, hacc_len, hacc, hq_len, hq, hxs => by
    unfold div1MinusGo
    rw [strictInt_eq]
    have hq_ne : qToList q ≠ [] := by
      intro he; rw [he] at hq_len; simp at hq_len; omega
    have hpop := qToList_popQ hq_ne
    set p := popQ q
    have hp1 : p.1 = if a ≤ k then div1Minus a f (k - a) else 0 := by
      have h0 := hq 0 (by omega)
      rw [← hpop] at h0
      simpa using h0
    have hx : x = f k := by
      have h0 := hxs 0 (by simp)
      simpa using h0
    have hy : x + p.1 = div1Minus a f k := by
      rw [hx, hp1, ← div1Minus_eq_rec ha f k]
    have hq'_list : qToList (pushQ (x + p.1) p.2) = qToList p.2 ++ [x + p.1] :=
      qToList_pushQ (x + p.1) p.2
    have hp2_len : (qToList p.2).length = a - 1 := by
      have := congrArg List.length hpop
      simp at this; omega
    have hq'_len : (qToList (pushQ (x + p.1) p.2)).length = a := by
      rw [hq'_list, List.length_append, hp2_len]; simp; omega
    have hacc'_len : ((x + p.1) :: acc).length = k + 1 := by simp [hacc_len]
    have hacc' : ∀ i < k + 1, ((x + p.1) :: acc).reverse.getD i 0 = div1Minus a f i := by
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
    have hq' : ∀ j < a, (qToList (pushQ (x + p.1) p.2)).getD j 0 =
        if a ≤ (k + 1) + j then div1Minus a f ((k + 1) + j - a) else 0 := by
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
    have hres := div1MinusGo_spec a ha f xs (k + 1) (pushQ (x + p.1) p.2) ((x + p.1) :: acc)
      hacc'_len hacc' hq'_len hq' hxs'
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

theorem prefixEq_div1MinusList {a L : Nat} {xs : List Int} {f : FPS}
    (ha : 1 ≤ a) (hp : PrefixEq L xs f) :
    PrefixEq L (div1MinusList a xs) (div1Minus a f) := by
  have hlen := hp.1
  unfold div1MinusList
  have ha0 : a ≠ 0 := by omega
  simp only [ha0, ↓reduceIte]
  by_cases ha1 : a = 1
  · subst ha1
    simp only [↓reduceIte]
    have h := div1Minus1Go_spec f xs 0 0 [] rfl (by intro i hi; omega) (by simp)
      (fun t ht => by simpa using hp.2 t (by omega))
    simpa [hlen] using h
  · simp only [ha1, ↓reduceIte]
    have h := div1MinusGo_spec a ha f xs 0 (List.replicate a 0, []) [] rfl (by intro i hi; omega)
      (by simp [qToList]) (by
        intro j hj
        have hna : ¬ a ≤ 0 + j := by omega
        simp only [qToList, List.reverse_nil, List.append_nil, hna, ↓reduceIte]
        rw [getD_eq_getElem_int (by simp; omega)]
        simp)
      (by intro t ht; simpa using hp.2 t (by omega))
    simpa [hlen] using h

theorem prefixEq_foldr_div1MinusList {L : Nat} : ∀ (S : List Nat) {xs : List Int} {f : FPS},
    (∀ a ∈ S, 1 ≤ a) → PrefixEq L xs f →
    PrefixEq L (S.foldr div1MinusList xs) (S.foldr div1Minus f)
  | [], _, _, _, hp => hp
  | a :: S, xs, f, hall, hp => by
    simp only [List.foldr_cons]
    exact prefixEq_div1MinusList (hall a (by simp))
      (prefixEq_foldr_div1MinusList S (fun b hb => hall b (List.mem_cons_of_mem a hb)) hp)

/-! ## Section 3: Basic list arithmetic and zero-padding -/

def padZero (L : Nat) (xs : List Int) : List Int :=
  if xs.length ≤ L then xs ++ List.replicate (L - xs.length) 0
  else xs.take L

lemma prefixEq_padZero {L : Nat} {xs : List Int} {f : FPS}
    (h : polyFPS xs = f) : PrefixEq L (padZero L xs) f := by
  unfold padZero
  split_ifs with hle
  · refine ⟨by simp; omega, fun i hi => ?_⟩
    rw [← h]; unfold polyFPS
    by_cases hi2 : i < xs.length
    · rw [getD_eq_getElem_int (by simp; omega), List.getElem_append_left hi2,
        ← getD_eq_getElem_int hi2]
    · rw [getD_eq_getElem_int (by simp; omega), List.getElem_append_right (by omega),
        getD_eq_zero_of_ge (by omega)]
      simp
  · refine ⟨by rw [List.length_take]; omega, fun i hi => ?_⟩
    rw [← h]; unfold polyFPS
    have hi2 : i < xs.length := by omega
    rw [getD_eq_getElem_int (by rw [List.length_take]; omega), List.getElem_take,
      ← getD_eq_getElem_int hi2]

def addList : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addList xs ys

lemma addList_length (xs ys : List Int) :
    (addList xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [addList]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addList]
    | cons y ys => simp [addList, ih]

lemma polyFPS_addList (xs ys : List Int) :
    polyFPS (addList xs ys) = addFPS (polyFPS xs) (polyFPS ys) := by
  funext n
  induction xs generalizing ys n with
  | nil => cases ys <;> simp [addList, polyFPS, addFPS]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addList, polyFPS, addFPS]
    | cons y ys =>
      cases n with
      | zero => simp [addList, polyFPS, addFPS]
      | succ n => simpa [addList, polyFPS, addFPS] using ih ys n

lemma prefixEq_addList {L : Nat} {xs ys : List Int} {f g : FPS}
    (hx : PrefixEq L xs f) (hy : PrefixEq L ys g) :
    PrefixEq L (addList xs ys) (addFPS f g) := by
  refine ⟨by rw [addList_length, hx.1, hy.1, Nat.max_self], fun i hi => ?_⟩
  have h := congrFun (polyFPS_addList xs ys) i
  unfold polyFPS addFPS at h
  dsimp only at h
  unfold addFPS
  rw [h, hx.2 i hi, hy.2 i hi]

def subList : List Int → List Int → List Int
  | [], ys => ys.map (-·)
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: subList xs ys

lemma subList_length (xs ys : List Int) :
    (subList xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [subList]
  | cons x xs ih =>
    cases ys with
    | nil => simp [subList]
    | cons y ys => simp [subList, ih]

lemma polyFPS_subList (xs ys : List Int) :
    polyFPS (subList xs ys) = subFPS (polyFPS xs) (polyFPS ys) := by
  funext n
  induction xs generalizing ys n with
  | nil =>
    induction ys generalizing n with
    | nil => simp [subList, polyFPS, subFPS]
    | cons y ys ihy =>
      cases n with
      | zero => simp [subList, polyFPS, subFPS]
      | succ n =>
        simp only [subList, polyFPS, subFPS, List.map_cons, List.getD_cons_succ, List.getD_nil]
        simpa [subList, polyFPS, subFPS] using ihy n
  | cons x xs ih =>
    cases ys with
    | nil => simp [subList, polyFPS, subFPS]
    | cons y ys =>
      cases n with
      | zero => simp [subList, polyFPS, subFPS]
      | succ n => simpa [subList, polyFPS, subFPS] using ih ys n

def scaleList (c : Int) (xs : List Int) : List Int := xs.map (c * ·)

lemma scaleList_length (c : Int) (xs : List Int) : (scaleList c xs).length = xs.length := by
  simp [scaleList]

lemma polyFPS_scaleList (c : Int) (xs : List Int) :
    polyFPS (scaleList c xs) = scaleFPS c (polyFPS xs) := by
  funext n
  unfold polyFPS scaleList scaleFPS
  dsimp only
  by_cases hn : n < xs.length
  · rw [getD_eq_getElem_int (by simp; omega), List.getElem_map, ← getD_eq_getElem_int hn]
  · rw [getD_eq_zero_of_ge (by simp; omega), getD_eq_zero_of_ge (by omega), mul_zero]

/-! ## Section 4: Incremental `boxFPS` stepping and fast symmetric `marginNumsList` -/

theorem boxFPS_symm : ∀ (h d : Nat), boxFPS h d = boxFPS d h := by
  have go : ∀ s h d, h + d = s → boxFPS h d = boxFPS d h := by
    intro s
    induction s with
    | zero =>
      intro h d hhd
      have hh : h = 0 := by omega
      have hd : d = 0 := by omega
      subst hh; subst hd; rfl
    | succ s ih =>
      intro h d hhd
      cases h with
      | zero => rw [boxFPS_zero_left, boxFPS_zero_right]
      | succ h =>
        cases d with
        | zero => rw [boxFPS_zero_right, boxFPS_zero_left]
        | succ d =>
          rw [boxFPS_pascal1 h d, boxFPS_pascal2 d h,
            ih (h + 1) d (by omega), ih h (d + 1) (by omega)]
  exact fun h d => go (h + d) h d rfl

theorem boxFPS_ratio_h (h d : Nat) :
    mul1Minus (h + 1) (boxFPS (h + 1) d) = mul1Minus (h + d + 1) (boxFPS h d) := by
  rw [boxFPS_symm (h + 1) d, boxFPS_symm h d, boxFPS_ratio_d d h, Nat.add_comm d h]

/-- Step `boxFPS (h + 1) d` down to `boxFPS h d` in one `mul1Minus` + `div1Minus` pass. -/
def stepDownH (h d : Nat) (b_succ : List Int) : List Int :=
  div1MinusList (h + d + 1) (mul1MinusList (h + 1) (b_succ.take (h * d + 1)))

lemma prefixEq_stepDownH (h d : Nat) {b_succ : List Int}
    (hp : PrefixEq ((h + 1) * d + 1) b_succ (boxFPS (h + 1) d)) :
    PrefixEq (h * d + 1) (stepDownH h d b_succ) (boxFPS h d) := by
  unfold stepDownH
  have hle : h * d + 1 ≤ (h + 1) * d + 1 := by
    have : (h + 1) * d = h * d + d := Nat.succ_mul h d
    omega
  have h1 := prefixEq_take hp hle
  have h2 := prefixEq_mul1MinusList (by omega : 1 ≤ h + 1) h1
  have h3 := prefixEq_div1MinusList (by omega : 1 ≤ h + d + 1) h2
  rw [boxFPS_ratio_h h d, div1Minus_mul1Minus (by omega : 1 ≤ h + d + 1)] at h3
  exact h3

/-- Step `boxFPS h d` up to `boxFPS h (d + 1)` in one `mul1Minus` + `div1Minus` pass. -/
def stepUpD (h d : Nat) (b_cur : List Int) : List Int :=
  div1MinusList (d + 1) (mul1MinusList (h + d + 1) (padZero (h * (d + 1) + 1) b_cur))

lemma prefixEq_stepUpD (h d : Nat) {b_cur : List Int}
    (hp : PrefixEq (h * d + 1) b_cur (boxFPS h d)) :
    PrefixEq (h * (d + 1) + 1) (stepUpD h d b_cur) (boxFPS h (d + 1)) := by
  unfold stepUpD
  have hpoly : polyFPS b_cur = boxFPS h d :=
    polyFPS_eq_of_prefixEq hp (fun m hm => boxFPS_eq_zero_of_gt (by omega))
  have h1 : PrefixEq (h * (d + 1) + 1) (padZero (h * (d + 1) + 1) b_cur) (boxFPS h d) :=
    prefixEq_padZero hpoly
  have h2 := prefixEq_mul1MinusList (by omega : 1 ≤ h + d + 1) h1
  have h3 := prefixEq_div1MinusList (by omega : 1 ≤ d + 1) h2
  rw [← boxFPS_ratio_d h d, div1Minus_mul1Minus (by omega : 1 ≤ d + 1)] at h3
  exact h3

/-- Add `sign * cur` to `acc` coefficient by coefficient (half-index accumulator for `subQ2`); the
shift is done by `addHalf`. -/
def addScaledZip (sign : Int) : List Int → List Int → List Int
  | [], acc => acc
  | c :: cs, [] => (sign * c) :: addScaledZip sign cs []
  | c :: cs, a :: as => (a + sign * c) :: addScaledZip sign cs as

def addHalf (sign : Int) : Nat → List Int → List Int → List Int
  | 0, cur, acc => addScaledZip sign cur acc
  | s + 1, cur, [] => 0 :: addHalf sign s cur []
  | s + 1, cur, a :: as => a :: addHalf sign s cur as

lemma polyFPS_addScaledZip (sign : Int) (cur acc : List Int) :
    polyFPS (addScaledZip sign cur acc) = addFPS (polyFPS acc) (scaleFPS sign (polyFPS cur)) := by
  funext n
  induction cur generalizing acc n with
  | nil => simp [addScaledZip, polyFPS, addFPS, scaleFPS]
  | cons c cs ih =>
    cases acc with
    | nil =>
      cases n with
      | zero => simp [addScaledZip, polyFPS, addFPS, scaleFPS]
      | succ n => simpa [addScaledZip, polyFPS, addFPS, scaleFPS] using ih [] n
    | cons a as =>
      cases n with
      | zero => simp [addScaledZip, polyFPS, addFPS, scaleFPS]
      | succ n => simpa [addScaledZip, polyFPS, addFPS, scaleFPS] using ih as n

lemma polyFPS_addHalf (sign : Int) (s : Nat) (cur acc : List Int) :
    polyFPS (addHalf sign s cur acc) =
      addFPS (polyFPS acc) (scaleFPS sign (shiftFPS s (polyFPS cur))) := by
  funext n
  induction s generalizing acc n with
  | zero =>
    rw [addHalf, polyFPS_addScaledZip, shiftFPS_zero]
  | succ s ih =>
    cases acc with
    | nil =>
      cases n with
      | zero => simp [addHalf, polyFPS, addFPS, scaleFPS, shiftFPS]
      | succ n =>
        have h := ih [] n
        simp only [addHalf, polyFPS, addFPS, scaleFPS, shiftFPS, List.getD_cons_succ, List.getD_nil,
          Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub] at h ⊢
        exact h
    | cons a as =>
      cases n with
      | zero => simp [addHalf, polyFPS, addFPS, scaleFPS, shiftFPS]
      | succ n =>
        have h := ih as n
        simp only [addHalf, polyFPS, addFPS, scaleFPS, shiftFPS, List.getD_cons_succ,
          Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub] at h ⊢
        exact h

/-- Interleave zero even coefficients with odd coefficients (structurally recursive on `od`). -/
def interleaveOddOnly : List Int → List Int
  | [] => []
  | o :: os => 0 :: o :: interleaveOddOnly os

/-- Interleave even-index and odd-index polynomials (structurally recursive on `ev`). -/
def interleaveEvenOdd : List Int → List Int → List Int
  | [], od => interleaveOddOnly od
  | e :: es, [] => e :: 0 :: interleaveEvenOdd es []
  | e :: es, o :: os => e :: o :: interleaveEvenOdd es os

lemma polyFPS_interleaveEvenOdd (ev od : List Int) (n : Nat) :
    polyFPS (interleaveEvenOdd ev od) n =
      if n % 2 = 0 then polyFPS ev (n / 2) else polyFPS od (n / 2) := by
  induction ev generalizing od n with
  | nil =>
    induction od generalizing n with
    | nil => simp [interleaveEvenOdd, interleaveOddOnly, polyFPS]
    | cons o os iho =>
      cases n with
      | zero => simp [interleaveEvenOdd, interleaveOddOnly, polyFPS]
      | succ n =>
        cases n with
        | zero => simp [interleaveEvenOdd, interleaveOddOnly, polyFPS]
        | succ n =>
          have h := iho n
          simp only [interleaveEvenOdd, interleaveOddOnly, polyFPS, List.getD_cons_succ, List.getD_nil] at h ⊢
          have hm : (n + 2) % 2 = n % 2 := by omega
          have hd : (n + 2) / 2 = n / 2 + 1 := by omega
          rw [hm, hd]
          split_ifs at h ⊢ with hp
          · exact h
          · exact h
  | cons e es ih =>
    cases od with
    | nil =>
      cases n with
      | zero => simp [interleaveEvenOdd, polyFPS]
      | succ n =>
        cases n with
        | zero => simp [interleaveEvenOdd, polyFPS]
        | succ n =>
          have h := ih [] n
          simp only [interleaveEvenOdd, polyFPS, List.getD_cons_succ, List.getD_nil] at h ⊢
          have hm : (n + 2) % 2 = n % 2 := by omega
          have hd : (n + 2) / 2 = n / 2 + 1 := by omega
          rw [hm, hd]
          split_ifs at h ⊢ with hp
          · exact h
          · exact h
    | cons o os =>
      cases n with
      | zero => simp [interleaveEvenOdd, polyFPS]
      | succ n =>
        cases n with
        | zero => simp [interleaveEvenOdd, polyFPS]
        | succ n =>
          have h := ih os n
          simp only [interleaveEvenOdd, polyFPS, List.getD_cons_succ] at h ⊢
          have hm : (n + 2) % 2 = n % 2 := by omega
          have hd : (n + 2) / 2 = n / 2 + 1 := by omega
          rw [hm, hd]
          split_ifs at h ⊢ with hp <;> exact h

/-- Update entry `idx` of a bucket list of `(even, odd)` polynomials. -/
def addBucket (idx : Nat) (sign : Int) (shift : Nat) (cur : List Int) :
    List (List Int × List Int) → List (List Int × List Int)
  | [] => []
  | (ev, od) :: bs =>
    match idx with
    | 0 =>
      if shift % 2 = 0 then (addHalf sign (shift / 2) cur ev, od) :: bs
      else (ev, addHalf sign (shift / 2) cur od) :: bs
    | i + 1 => (ev, od) :: addBucket i sign shift cur bs

lemma addBucket_length (idx : Nat) (sign : Int) (shift : Nat) (cur : List Int)
    (bs : List (List Int × List Int)) :
    (addBucket idx sign shift cur bs).length = bs.length := by
  induction bs generalizing idx with
  | nil => simp [addBucket]
  | cons b bs ih =>
    cases idx with
    | zero => unfold addBucket; split_ifs <;> rfl
    | succ i => simp [addBucket, ih]

def bucketFPS (bs : List (List Int × List Int)) (idx : Nat) : FPS :=
  let p := bs.getD idx ([], [])
  polyFPS (interleaveEvenOdd p.1 p.2)

lemma bucketFPS_addBucket (idx : Nat) (sign : Int) (shift : Nat) (cur : List Int)
    (bs : List (List Int × List Int)) (hidx : idx < bs.length) (j : Nat) :
    bucketFPS (addBucket idx sign shift cur bs) j =
      if j = idx then
        addFPS (bucketFPS bs j) (scaleFPS sign (shiftFPS shift (subQ2 (polyFPS cur))))
      else bucketFPS bs j := by
  induction bs generalizing idx j with
  | nil => simp at hidx
  | cons b bs ih =>
    rcases b with ⟨ev, od⟩
    cases idx with
    | zero =>
      cases j with
      | zero =>
        simp only [↓reduceIte]
        funext n
        unfold bucketFPS addBucket addFPS scaleFPS shiftFPS subQ2
        by_cases hsh : shift % 2 = 0
        · simp only [hsh, ↓reduceIte, List.getD_cons_zero, polyFPS_interleaveEvenOdd,
            polyFPS_addHalf, addFPS, scaleFPS, shiftFPS]
          by_cases hn : n % 2 = 0
          · simp only [hn, ↓reduceIte]
            by_cases hle : shift / 2 ≤ n / 2
            · have hle2 : shift ≤ n := by omega
              have hpar : (n - shift) % 2 = 0 := by omega
              have hdiv : (n - shift) / 2 = n / 2 - shift / 2 := by omega
              simp only [hle, hle2, hpar, hdiv, ↓reduceIte]
            · have hle2 : ¬ shift ≤ n := by omega
              simp only [hle, hle2, ↓reduceIte, mul_zero, add_zero]
          · simp only [hn, ↓reduceIte]
            by_cases hle2 : shift ≤ n
            · have hpar : ¬ (n - shift) % 2 = 0 := by omega
              simp only [hle2, hpar, ↓reduceIte, mul_zero, add_zero]
            · simp only [hle2, ↓reduceIte, mul_zero, add_zero]
        · simp only [hsh, ↓reduceIte, List.getD_cons_zero, polyFPS_interleaveEvenOdd,
            polyFPS_addHalf, addFPS, scaleFPS, shiftFPS]
          by_cases hn : n % 2 = 0
          · simp only [hn, ↓reduceIte]
            by_cases hle2 : shift ≤ n
            · have hpar : ¬ (n - shift) % 2 = 0 := by omega
              simp only [hle2, hpar, ↓reduceIte, mul_zero, add_zero]
            · simp only [hle2, ↓reduceIte, mul_zero, add_zero]
          · simp only [hn, ↓reduceIte]
            by_cases hle : shift / 2 ≤ n / 2
            · have hle2 : shift ≤ n := by omega
              have hpar : (n - shift) % 2 = 0 := by omega
              have hdiv : (n - shift) / 2 = n / 2 - shift / 2 := by omega
              simp only [hle, hle2, hpar, hdiv, ↓reduceIte]
            · have hle2 : ¬ shift ≤ n := by omega
              simp only [hle, hle2, ↓reduceIte, mul_zero, add_zero]
      | succ j =>
        have hne : j + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        unfold bucketFPS addBucket
        split_ifs <;> simp
    | succ i =>
      cases j with
      | zero =>
        have hne : 0 ≠ i + 1 := by omega
        simp only [hne, ↓reduceIte]
        rfl
      | succ j =>
        have hrec := ih i (by simp at hidx; omega) j
        unfold bucketFPS addBucket
        simp only [List.getD_cons_succ, Nat.succ_inj]
        exact hrec

private lemma prod_bound_half (d r : Nat) (hr : r ≤ d) :
    r * (d - r) ≤ (d / 2) * ((d + 1) / 2) := by
  have h1 : 4 * (r * (d - r)) ≤ d * d := by
    have : 2 * r ≤ d ∨ d ≤ 2 * r := Nat.le_total _ _
    rcases this with h | h
    · have : (d - 2 * r) * (d - 2 * r) ≥ 0 := Nat.zero_le _
      zify [hr, h] at this ⊢
      nlinarith
    · have : (2 * r - d) * (2 * r - d) ≥ 0 := Nat.zero_le _
      zify [hr, h] at this ⊢
      nlinarith
  have h2 : d * d ≤ 4 * ((d / 2) * ((d + 1) / 2)) + 1 := by
    have hpar : d = 2 * (d / 2) ∨ d = 2 * (d / 2) + 1 := by omega
    rcases hpar with hd | hd
    · have h3 : (d + 1) / 2 = d / 2 := by omega
      rw [h3]; nlinarith
    · have h3 : (d + 1) / 2 = d / 2 + 1 := by omega
      rw [h3]; nlinarith
  omega

private lemma mulFPS_boxFPS_eq_zero_of_gt {h d r n : Nat} (hr : r ≤ d)
    (hgt : h * d + r * (d - r) < n) :
    mulFPS (boxFPS h d) (boxFPS r (d - r)) n = 0 := by
  unfold mulFPS
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases h1 : h * d < i
  · rw [boxFPS_eq_zero_of_gt h1, zero_mul]
  · have h2 : r * (d - r) < n - i := by omega
    rw [boxFPS_eq_zero_of_gt h2, mul_zero]

/-- Add both symmetric terms `r` and `d - r` (when `r < d - r`) using the same `cur`. -/
def addSymOne (h d m0 : Nat) (sgnH : Int) (r : Nat) (sgnR : Int) (cur : List Int)
    (bs : List (List Int × List Int)) : List (List Int × List Int) :=
  let E1 := h + 1 + r
  let sh1 := 2 * d + r * (r - 1) + m0 * E1
  let bs1 := addBucket (E1 - 1) (sgnH * sgnR) sh1 cur bs
  let r2 := d - r
  if r < r2 then
    let E2 := h + 1 + r2
    let sh2 := 2 * d + r2 * (r2 - 1) + m0 * E2
    let sgnR2 : Int := if r2 % 2 = 0 then 1 else -1
    addBucket (E2 - 1) (sgnH * sgnR2) sh2 cur bs1
  else bs1

/-- Add the shared `(H = k, A = 2*d)` (`+1, m0=1`) and `(H = k+1, A = 2*d+1)` (`-1, m0=3`) pair. -/
def addSymPair (h d : Nat) (r : Nat) (sgnR : Int) (cur : List Int)
    (bs : List (List Int × List Int)) : List (List Int × List Int) :=
  let bs1 := addSymOne h d 1 1 r sgnR cur bs
  addSymOne h d 3 (-1) r sgnR cur bs1

/-- Loop over `r = 0 .. d / 2` using `r ↔ d - r` symmetry and `boxFPS_ratio_swap`. -/
def accForRSym (d h m0 : Nat) (sgnH : Int) (isPair : Bool) :
    Nat → Nat → Int → List Int → List (List Int × List Int) → List (List Int × List Int)
  | 0, _, _, _, bs => bs
  | rem + 1, r, sgnR, cur, bs =>
    let bs' :=
      if isPair then addSymPair h d r sgnR cur bs
      else addSymOne h d m0 sgnH r sgnR cur bs
    match rem with
    | 0 => bs'
    | _ + 1 =>
      let cur' := div1MinusList (r + 1) (mul1MinusList (d - r) cur)
      accForRSym d h m0 sgnH isPair rem (r + 1) (-sgnR) cur' bs'

/-- Accumulate `bRatioFPS k - bRatioFPS (k + 1)` incrementally across `d = 0 .. k / 2`. -/
def accByD (k : Nat) :
    Nat → Nat → List Int → List (List Int × List Int) → List (List Int × List Int)
  | 0, _, _, bs => bs
  | rem + 1, d, b_hi, bs =>
    let h_hi := k - 2 * d
    let L_hi := h_hi * d + (d / 2) * ((d + 1) / 2) + 1
    let bs1 := accForRSym d h_hi 1 (-1) false (d / 2 + 1) 0 1 (padZero L_hi b_hi) bs
    if 2 * d < k then
      let h_mid := k - 1 - 2 * d
      let b_mid := stepDownH h_mid d b_hi
      let L_mid := h_mid * d + (d / 2) * ((d + 1) / 2) + 1
      let bs2 := accForRSym d h_mid 1 1 true (d / 2 + 1) 0 1 (padZero L_mid b_mid) bs1
      if 2 * d + 1 < k then
        let h_lo := k - 2 - 2 * d
        let b_lo := stepDownH h_lo d b_mid
        let L_lo := h_lo * d + (d / 2) * ((d + 1) / 2) + 1
        let bs3 := accForRSym d h_lo 3 1 false (d / 2 + 1) 0 1 (padZero L_lo b_lo) bs2
        match rem with
        | 0 => bs3
        | _ + 1 => accByD k rem (d + 1) (stepUpD h_lo d b_lo) bs3
      else bs2
    else bs1

/-- Strip leading zeros. `trimZeros` applies it to the reversed coefficient list. -/
def trimZerosRev : List Int → List Int
  | [] => []
  | x :: xs => if x == 0 then trimZerosRev xs else x :: xs

def trimZeros (xs : List Int) : List Int := (trimZerosRev xs.reverse).reverse

lemma polyFPS_append_zero (xs : List Int) : polyFPS (xs ++ [0]) = polyFPS xs := by
  funext n
  unfold polyFPS
  by_cases hn : n < xs.length
  · rw [getD_eq_getElem_int (by simp; omega), List.getElem_append_left hn, ← getD_eq_getElem_int hn]
  · by_cases heq : n = xs.length
    · subst heq
      rw [getD_eq_getElem_int (by simp), List.getElem_append_right (Nat.le_refl _),
        getD_eq_zero_of_ge (Nat.le_refl _)]
      simp
    · rw [getD_eq_zero_of_ge (by simp; omega), getD_eq_zero_of_ge (by omega)]

lemma polyFPS_trimZeros (xs : List Int) : polyFPS (trimZeros xs) = polyFPS xs := by
  unfold trimZeros
  have h : ∀ (ys : List Int), polyFPS (trimZerosRev ys).reverse = polyFPS ys.reverse := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y tl ih =>
      unfold trimZerosRev
      split_ifs with hy
      · have hy0 : y = 0 := eq_of_beq hy
        subst hy0
        rw [ih, List.reverse_cons, polyFPS_append_zero]
      · rfl
  simpa using h xs.reverse

/-- Exact margin numerators `(E, num_E)` for `E = 1 .. k + 1`, with zero polynomial multiplications. -/
def marginNumsList (k : Nat) : List (Nat × List Int) :=
  let init : List (List Int × List Int) := List.replicate (k + 1) ([], [])
  let bs := accByD k (k / 2 + 1) 0 [1] init
  (List.range (k + 1)).zipWith (fun idx p => (idx + 1, trimZeros (interleaveEvenOdd p.1 p.2))) bs

/-- Numerator for bucket `E` of `bRatioFPS H`, at one hook length `H`. The difference of two of them,
`marginNumFPS k E`, belongs to `marginRatio k = bRatioFPS k - bRatioFPS (k + 1)`. -/
def bNumForE (H E : Nat) : FPS := fun n =>
  ∑ A ∈ Finset.range H, ∑ r ∈ Finset.range (A / 2 + 1),
    if H - 1 - A + 1 + r = E then bNumTerm H A r n else 0

def marginNumFPS (k E : Nat) : FPS := subFPS (bNumForE k E) (bNumForE (k + 1) E)

def marginRatio (k : Nat) : FPS := subFPS (bRatioFPS k) (bRatioFPS (k + 1))

private lemma neg_one_pow_ite (r : Nat) : (if r % 2 = 0 then (1 : Int) else -1) = (-1 : Int) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← ih]
    by_cases h : r % 2 = 0
    · have h1 : (r + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (r + 1) % 2 = 0 := by omega
      simp [h, h1]

private lemma sum_range_symm (d : Nat) (f : Nat → Int) :
    ∑ r ∈ Finset.range (d + 1), f r =
      ∑ r ∈ Finset.range (d / 2 + 1), (f r + if r < d - r then f (d - r) else 0) := by
  rw [Finset.sum_add_distrib]
  have hsplit : Finset.range (d + 1) =
      Finset.range (d / 2 + 1) ∪ (Finset.range (d + 1)).filter (fun r => d / 2 + 1 ≤ r) := by
    ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
  have hdisj : Disjoint (Finset.range (d / 2 + 1))
      ((Finset.range (d + 1)).filter (fun r => d / 2 + 1 ≤ r)) := by
    rw [Finset.disjoint_left]; intro r h1 h2
    simp only [Finset.mem_range, Finset.mem_filter] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun r _ => d - r) ?_ ?_ ?_ ?_
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega
  · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂; omega
  · intro s hs; simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
    exact ⟨d - s, ⟨by omega, by omega⟩, by omega⟩
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr; congr 1; omega

private lemma sum_range_even_odd (M K : Nat) (hMK : M ≤ 2 * K) (f : Nat → Int) :
    ∑ A ∈ Finset.range M, f A =
      ∑ d ∈ Finset.range K,
        ((if 2 * d < M then f (2 * d) else 0) + (if 2 * d + 1 < M then f (2 * d + 1) else 0)) := by
  induction K generalizing M with
  | zero =>
    have hM0 : M = 0 := by omega
    subst hM0; simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    by_cases h1 : M ≤ 2 * K
    · have h2 : ¬ 2 * K < M := by omega
      have h3 : ¬ 2 * K + 1 < M := by omega
      simp only [h2, h3, ↓reduceIte, add_zero]
      exact ih M h1
    · by_cases h2 : M = 2 * K + 1
      · subst h2
        rw [Finset.sum_range_succ (n := 2 * K), ih (2 * K) (Nat.le_refl _)]
        have hlt1 : 2 * K < 2 * K + 1 := by omega
        have hlt2 : ¬ 2 * K + 1 < 2 * K + 1 := by omega
        simp only [hlt1, hlt2, ↓reduceIte, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd' : d < K := Finset.mem_range.mp hd
        have a1 : 2 * d < 2 * K := by omega
        have a2 : 2 * d + 1 < 2 * K := by omega
        have b1 : 2 * d < 2 * K + 1 := by omega
        have b2 : 2 * d + 1 < 2 * K + 1 := by omega
        simp [a1, a2, b1, b2]
      · have hM_eq : M = 2 * K + 2 := by omega
        subst hM_eq
        rw [Finset.sum_range_succ (n := 2 * K + 1), Finset.sum_range_succ (n := 2 * K),
          ih (2 * K) (Nat.le_refl _)]
        have hlt1 : 2 * K < 2 * K + 2 := by omega
        have hlt2 : 2 * K + 1 < 2 * K + 2 := by omega
        simp only [hlt1, hlt2, ↓reduceIte]
        have hcongr : ∑ d ∈ Finset.range K,
            ((if 2 * d < 2 * K then f (2 * d) else 0) + (if 2 * d + 1 < 2 * K then f (2 * d + 1) else 0)) =
            ∑ d ∈ Finset.range K,
              ((if 2 * d < 2 * K + 2 then f (2 * d) else 0) + (if 2 * d + 1 < 2 * K + 2 then f (2 * d + 1) else 0)) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd' : d < K := Finset.mem_range.mp hd
          have a1 : 2 * d < 2 * K := by omega
          have a2 : 2 * d + 1 < 2 * K := by omega
          have b1 : 2 * d < 2 * K + 2 := by omega
          have b2 : 2 * d + 1 < 2 * K + 2 := by omega
          simp [a1, a2, b1, b2]
        rw [hcongr]; ring

private lemma addSymOne_length (h d m0 : Nat) (sgnH : Int) (r : Nat) (sgnR : Int) (cur : List Int)
    (bs : List (List Int × List Int)) :
    (addSymOne h d m0 sgnH r sgnR cur bs).length = bs.length := by
  unfold addSymOne
  dsimp only
  split_ifs <;> simp [addBucket_length]

private lemma addSymPair_length (h d : Nat) (r : Nat) (sgnR : Int) (cur : List Int)
    (bs : List (List Int × List Int)) :
    (addSymPair h d r sgnR cur bs).length = bs.length := by
  unfold addSymPair
  rw [addSymOne_length, addSymOne_length]

private lemma accForRSym_length (d h m0 : Nat) (sgnH : Int) (isPair : Bool) :
    ∀ (rem r : Nat) (sgnR : Int) (cur : List Int) (bs : List (List Int × List Int)),
      (accForRSym d h m0 sgnH isPair rem r sgnR cur bs).length = bs.length
  | 0, _, _, _, _ => rfl
  | 1, r, sgnR, cur, bs => by
    unfold accForRSym; split_ifs <;> simp [addSymOne_length, addSymPair_length]
  | rem + 2, r, sgnR, cur, bs => by
    unfold accForRSym
    rw [accForRSym_length d h m0 sgnH isPair (rem + 1)]
    split_ifs <;> simp [addSymOne_length, addSymPair_length]

private lemma accByD_length (k : Nat) :
    ∀ (rem d : Nat) (b_hi : List Int) (bs : List (List Int × List Int)),
      (accByD k rem d b_hi bs).length = bs.length
  | 0, _, _, _ => rfl
  | rem + 1, d, b_hi, bs => by
    unfold accByD
    split_ifs
    · cases rem with
      | zero => simp [accForRSym_length]
      | succ rem' =>
        rw [accByD_length k (rem' + 1), accForRSym_length, accForRSym_length, accForRSym_length]
    · simp [accForRSym_length]
    · simp [accForRSym_length]

private lemma bucketFPS_addSymOne (H A : Nat) (sgnH : Int) (hAH : A < H)
    (d h m0 : Nat) (hd : d = A / 2) (hh : h = H - 1 - A) (hm0 : m0 = if A % 2 = 0 then 1 else 3)
    (r : Nat) (hrd : r ≤ d) (cur : List Int)
    (hcur : polyFPS cur = mulFPS (boxFPS h d) (boxFPS r (d - r)))
    (bs : List (List Int × List Int)) (hbs : H ≤ bs.length) (j : Nat) (n : Nat) :
    bucketFPS (addSymOne h d m0 sgnH r ((-1 : Int) ^ r) cur bs) j n =
      bucketFPS bs j n +
        (if h + 1 + r = j + 1 then sgnH * bNumTerm H A r n else 0) +
        (if r < d - r then
          (if h + 1 + (d - r) = j + 1 then sgnH * bNumTerm H A (d - r) n else 0)
        else 0) := by
  have hE1_lt : h + 1 + r - 1 < bs.length := by omega
  have hterm1 : scaleFPS (sgnH * (-1 : Int) ^ r)
      (shiftFPS (2 * d + r * (r - 1) + m0 * (h + 1 + r)) (subQ2 (polyFPS cur))) n =
      sgnH * bNumTerm H A r n := by
    rw [hcur]; unfold bNumTerm scaleFPS shiftFPS subQ2; rw [← hd, ← hh, ← hm0]; split_ifs <;> ring
  have hstep1 := congrFun (bucketFPS_addBucket (h + 1 + r - 1) (sgnH * (-1 : Int) ^ r)
    (2 * d + r * (r - 1) + m0 * (h + 1 + r)) cur bs hE1_lt j) n
  simp only [show (j = h + 1 + r - 1) ↔ (h + 1 + r = j + 1) by omega] at hstep1
  set bs1 := addBucket (h + 1 + r - 1) (sgnH * (-1 : Int) ^ r)
    (2 * d + r * (r - 1) + m0 * (h + 1 + r)) cur bs
  have hbs1_eq : bucketFPS bs1 j n =
      bucketFPS bs j n + if h + 1 + r = j + 1 then sgnH * bNumTerm H A r n else 0 := by
    rw [hstep1]; split_ifs <;> simp [addFPS, hterm1]
  unfold addSymOne
  dsimp only
  by_cases hlt : r < d - r
  · simp only [hlt, ↓reduceIte]
    have hE2_lt : h + 1 + (d - r) - 1 < bs1.length := by
      rw [addBucket_length]; omega
    have hcur2 : polyFPS cur = mulFPS (boxFPS h d) (boxFPS (d - r) (d - (d - r))) := by
      rw [hcur, show d - (d - r) = r by omega, boxFPS_symm r (d - r)]
    have hterm2 : scaleFPS (sgnH * (if (d - r) % 2 = 0 then (1 : Int) else -1))
        (shiftFPS (2 * d + (d - r) * (d - r - 1) + m0 * (h + 1 + (d - r))) (subQ2 (polyFPS cur))) n =
        sgnH * bNumTerm H A (d - r) n := by
      rw [neg_one_pow_ite, hcur2]; unfold bNumTerm scaleFPS shiftFPS subQ2
      rw [← hd, ← hh, ← hm0]; split_ifs <;> ring
    have hstep2 := congrFun (bucketFPS_addBucket (h + 1 + (d - r) - 1)
      (sgnH * (if (d - r) % 2 = 0 then (1 : Int) else -1))
      (2 * d + (d - r) * (d - r - 1) + m0 * (h + 1 + (d - r))) cur bs1 hE2_lt j) n
    simp only [show (j = h + 1 + (d - r) - 1) ↔ (h + 1 + (d - r) = j + 1) by omega] at hstep2
    change bucketFPS (addBucket (h + 1 + (d - r) - 1)
      (sgnH * (if (d - r) % 2 = 0 then (1 : Int) else -1))
      (2 * d + (d - r) * (d - r - 1) + m0 * (h + 1 + (d - r))) cur bs1) j n = _
    rw [hstep2]
    by_cases hj2 : h + 1 + (d - r) = j + 1
    · simp only [hj2, ↓reduceIte]
      unfold addFPS; rw [hbs1_eq, ← hj2, hterm2]
    · simp only [hj2, ↓reduceIte]
      rw [hbs1_eq]; ring
  · simp only [hlt, ↓reduceIte]
    change bucketFPS bs1 j n = _
    rw [hbs1_eq]; ring

private lemma accForRSym_single_spec (H A : Nat) (sgnH : Int) (hAH : A < H)
    (d h m0 : Nat) (hd : d = A / 2) (hh : h = H - 1 - A) (hm0 : m0 = if A % 2 = 0 then 1 else 3)
    (L : Nat) (hL : L = h * d + (d / 2) * ((d + 1) / 2) + 1) :
    ∀ (rem r : Nat) (hrem : r + rem ≤ d / 2 + 1) (cur : List Int) (bs : List (List Int × List Int)),
      H ≤ bs.length →
      PrefixEq L cur (mulFPS (boxFPS h d) (boxFPS r (d - r))) →
      ∀ j < bs.length, ∀ n,
        bucketFPS (accForRSym d h m0 sgnH false rem r ((-1 : Int) ^ r) cur bs) j n =
          bucketFPS bs j n +
            ∑ t ∈ Finset.range rem,
              ((if h + 1 + (r + t) = j + 1 then sgnH * bNumTerm H A (r + t) n else 0) +
                if r + t < d - (r + t) then
                  (if h + 1 + (d - (r + t)) = j + 1 then sgnH * bNumTerm H A (d - (r + t)) n else 0)
                else 0)
  | 0, _, _, _, bs, _, _, _, _, _ => by simp [accForRSym]
  | rem + 1, r, hrem, cur, bs, hbs, hcur, j, hj, n => by
    have hrd : r ≤ d := by omega
    have hcur_eq : polyFPS cur = mulFPS (boxFPS h d) (boxFPS r (d - r)) :=
      polyFPS_eq_of_prefixEq hcur (fun m hm =>
        mulFPS_boxFPS_eq_zero_of_gt hrd (by have := prod_bound_half d r hrd; omega))
    have hstep := bucketFPS_addSymOne H A sgnH hAH d h m0 hd hh hm0 r hrd cur hcur_eq bs hbs j n
    cases rem with
    | zero =>
      unfold accForRSym
      dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Finset.sum_range_one, Nat.add_zero]
      rw [hstep]; ring
    | succ rem' =>
      unfold accForRSym
      dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hr_lt : r < d := by omega
      have hcur1 := prefixEq_mul1MinusList (by omega : 1 ≤ d - r) hcur
      have hcur2 := prefixEq_div1MinusList (by omega : 1 ≤ r + 1) hcur1
      have hswap : div1Minus (r + 1) (mul1Minus (d - r) (mulFPS (boxFPS h d) (boxFPS r (d - r)))) =
          mulFPS (boxFPS h d) (boxFPS (r + 1) (d - (r + 1))) := by
        rw [mul1Minus_mulFPS_right, div1Minus_mulFPS_right]
        congr 1
        have hsub : d - r = (d - (r + 1)) + 1 := by omega
        rw [hsub, ← boxFPS_ratio_swap r (d - (r + 1)), div1Minus_mul1Minus (by omega)]
      rw [hswap] at hcur2
      have hpow : -((-1 : Int) ^ r) = (-1 : Int) ^ (r + 1) := by rw [pow_succ]; ring
      rw [hpow]
      have hbs'_len : (addSymOne h d m0 sgnH r ((-1 : Int) ^ r) cur bs).length = bs.length :=
        addSymOne_length ..
      have hrec := accForRSym_single_spec H A sgnH hAH d h m0 hd hh hm0 L hL (rem' + 1) (r + 1)
        (by omega) (div1MinusList (r + 1) (mul1MinusList (d - r) cur))
        (addSymOne h d m0 sgnH r ((-1 : Int) ^ r) cur bs) (by omega) hcur2 j (by omega) n
      rw [hrec, hstep, Finset.sum_range_succ' (n := rem' + 1)]
      simp only [Nat.add_zero]
      have hreidx : ∑ t ∈ Finset.range (rem' + 1),
          ((if h + 1 + (r + 1 + t) = j + 1 then sgnH * bNumTerm H A (r + 1 + t) n else 0) +
            if r + 1 + t < d - (r + 1 + t) then
              (if h + 1 + (d - (r + 1 + t)) = j + 1 then sgnH * bNumTerm H A (d - (r + 1 + t)) n else 0)
            else 0) =
          ∑ t ∈ Finset.range (rem' + 1),
          ((if h + 1 + (r + (t + 1)) = j + 1 then sgnH * bNumTerm H A (r + (t + 1)) n else 0) +
            if r + (t + 1) < d - (r + (t + 1)) then
              (if h + 1 + (d - (r + (t + 1))) = j + 1 then sgnH * bNumTerm H A (d - (r + (t + 1))) n else 0)
            else 0) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [show r + 1 + t = r + (t + 1) by omega]
      rw [hreidx]; ring

private lemma accForRSym_pair_spec (k d h : Nat) (hdk : 2 * d < k) (hh : h = k - 1 - 2 * d)
    (L : Nat) (hL : L = h * d + (d / 2) * ((d + 1) / 2) + 1) :
    ∀ (rem r : Nat) (hrem : r + rem ≤ d / 2 + 1) (cur : List Int) (bs : List (List Int × List Int)),
      k + 1 ≤ bs.length →
      PrefixEq L cur (mulFPS (boxFPS h d) (boxFPS r (d - r))) →
      ∀ j < bs.length, ∀ n,
        bucketFPS (accForRSym d h 1 1 true rem r ((-1 : Int) ^ r) cur bs) j n =
          bucketFPS bs j n +
            ∑ t ∈ Finset.range rem,
              (((if h + 1 + (r + t) = j + 1 then (1 : Int) * bNumTerm k (2 * d) (r + t) n else 0) +
                if r + t < d - (r + t) then
                  (if h + 1 + (d - (r + t)) = j + 1 then (1 : Int) * bNumTerm k (2 * d) (d - (r + t)) n else 0)
                else 0) +
              ((if h + 1 + (r + t) = j + 1 then (-1 : Int) * bNumTerm (k + 1) (2 * d + 1) (r + t) n else 0) +
                if r + t < d - (r + t) then
                  (if h + 1 + (d - (r + t)) = j + 1 then (-1 : Int) * bNumTerm (k + 1) (2 * d + 1) (d - (r + t)) n else 0)
                else 0))
  | 0, _, _, _, bs, _, _, _, _, _ => by simp [accForRSym]
  | rem + 1, r, hrem, cur, bs, hbs, hcur, j, hj, n => by
    have hrd : r ≤ d := by omega
    have hcur_eq : polyFPS cur = mulFPS (boxFPS h d) (boxFPS r (d - r)) :=
      polyFPS_eq_of_prefixEq hcur (fun m hm =>
        mulFPS_boxFPS_eq_zero_of_gt hrd (by have := prod_bound_half d r hrd; omega))
    have hstep1 := bucketFPS_addSymOne k (2 * d) 1 hdk d h 1 (by omega) hh (by simp) r hrd cur
      hcur_eq bs (by omega) j n
    have hstep2 := bucketFPS_addSymOne (k + 1) (2 * d + 1) (-1) (by omega) d h 3 (by omega)
      (by omega) (by simp) r hrd cur hcur_eq (addSymOne h d 1 1 r ((-1 : Int) ^ r) cur bs)
      (by rw [addSymOne_length]; exact hbs) j n
    have hpair : bucketFPS (addSymPair h d r ((-1 : Int) ^ r) cur bs) j n =
        bucketFPS bs j n +
        (((if h + 1 + r = j + 1 then (1 : Int) * bNumTerm k (2 * d) r n else 0) +
          if r < d - r then (if h + 1 + (d - r) = j + 1 then (1 : Int) * bNumTerm k (2 * d) (d - r) n else 0) else 0) +
        ((if h + 1 + r = j + 1 then (-1 : Int) * bNumTerm (k + 1) (2 * d + 1) r n else 0) +
          if r < d - r then (if h + 1 + (d - r) = j + 1 then (-1 : Int) * bNumTerm (k + 1) (2 * d + 1) (d - r) n else 0) else 0)) := by
      unfold addSymPair; rw [hstep2, hstep1]; ring
    cases rem with
    | zero =>
      unfold accForRSym
      dsimp only
      simp only [↓reduceIte, Nat.zero_add, Finset.sum_range_one, Nat.add_zero]
      rw [hpair]
    | succ rem' =>
      unfold accForRSym
      dsimp only
      simp only [↓reduceIte]
      have hr_lt : r < d := by omega
      have hcur1 := prefixEq_mul1MinusList (by omega : 1 ≤ d - r) hcur
      have hcur2 := prefixEq_div1MinusList (by omega : 1 ≤ r + 1) hcur1
      have hswap : div1Minus (r + 1) (mul1Minus (d - r) (mulFPS (boxFPS h d) (boxFPS r (d - r)))) =
          mulFPS (boxFPS h d) (boxFPS (r + 1) (d - (r + 1))) := by
        rw [mul1Minus_mulFPS_right, div1Minus_mulFPS_right]
        congr 1
        have hsub : d - r = (d - (r + 1)) + 1 := by omega
        rw [hsub, ← boxFPS_ratio_swap r (d - (r + 1)), div1Minus_mul1Minus (by omega)]
      rw [hswap] at hcur2
      have hpow : -((-1 : Int) ^ r) = (-1 : Int) ^ (r + 1) := by rw [pow_succ]; ring
      rw [hpow]
      have hbs'_len : (addSymPair h d r ((-1 : Int) ^ r) cur bs).length = bs.length :=
        addSymPair_length ..
      have hrec := accForRSym_pair_spec k d h hdk hh L hL (rem' + 1) (r + 1) (by omega)
        (div1MinusList (r + 1) (mul1MinusList (d - r) cur))
        (addSymPair h d r ((-1 : Int) ^ r) cur bs) (by omega) hcur2 j (by omega) n
      rw [hrec, hpair, Finset.sum_range_succ' (n := rem' + 1)]
      simp only [Nat.add_zero]
      have hreidx : ∑ t ∈ Finset.range (rem' + 1),
          (((if h + 1 + (r + 1 + t) = j + 1 then (1 : Int) * bNumTerm k (2 * d) (r + 1 + t) n else 0) +
            if r + 1 + t < d - (r + 1 + t) then
              (if h + 1 + (d - (r + 1 + t)) = j + 1 then (1 : Int) * bNumTerm k (2 * d) (d - (r + 1 + t)) n else 0)
            else 0) +
          ((if h + 1 + (r + 1 + t) = j + 1 then (-1 : Int) * bNumTerm (k + 1) (2 * d + 1) (r + 1 + t) n else 0) +
            if r + 1 + t < d - (r + 1 + t) then
              (if h + 1 + (d - (r + 1 + t)) = j + 1 then (-1 : Int) * bNumTerm (k + 1) (2 * d + 1) (d - (r + 1 + t)) n else 0)
            else 0)) =
          ∑ t ∈ Finset.range (rem' + 1),
          (((if h + 1 + (r + (t + 1)) = j + 1 then (1 : Int) * bNumTerm k (2 * d) (r + (t + 1)) n else 0) +
            if r + (t + 1) < d - (r + (t + 1)) then
              (if h + 1 + (d - (r + (t + 1))) = j + 1 then (1 : Int) * bNumTerm k (2 * d) (d - (r + (t + 1))) n else 0)
            else 0) +
          ((if h + 1 + (r + (t + 1)) = j + 1 then (-1 : Int) * bNumTerm (k + 1) (2 * d + 1) (r + (t + 1)) n else 0) +
            if r + (t + 1) < d - (r + (t + 1)) then
              (if h + 1 + (d - (r + (t + 1))) = j + 1 then (-1 : Int) * bNumTerm (k + 1) (2 * d + 1) (d - (r + (t + 1))) n else 0)
            else 0)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [show r + 1 + t = r + (t + 1) by omega]
      rw [hreidx]; ring

private lemma accByD_spec (k : Nat) :
    ∀ (rem d : Nat) (hrem : d + rem = k / 2 + 1) (b_hi : List Int) (bs : List (List Int × List Int)),
      bs.length = k + 1 →
      PrefixEq ((k - 2 * d) * d + 1) b_hi (boxFPS (k - 2 * d) d) →
      ∀ j < k + 1, ∀ n,
        bucketFPS (accByD k rem d b_hi bs) j n =
          bucketFPS bs j n +
            ∑ t ∈ Finset.range rem,
              let dd := d + t
              ((if 2 * dd < k then
                  ∑ r ∈ Finset.range (dd + 1),
                    if k - 1 - 2 * dd + 1 + r = j + 1 then bNumTerm k (2 * dd) r n else 0
                else 0) +
               (if 2 * dd + 1 < k then
                  ∑ r ∈ Finset.range (dd + 1),
                    if k - 1 - (2 * dd + 1) + 1 + r = j + 1 then bNumTerm k (2 * dd + 1) r n else 0
                else 0) -
               (if 2 * dd < k + 1 then
                  ∑ r ∈ Finset.range (dd + 1),
                    if k + 1 - 1 - 2 * dd + 1 + r = j + 1 then bNumTerm (k + 1) (2 * dd) r n else 0
                else 0) -
               (if 2 * dd + 1 < k + 1 then
                  ∑ r ∈ Finset.range (dd + 1),
                    if k + 1 - 1 - (2 * dd + 1) + 1 + r = j + 1 then bNumTerm (k + 1) (2 * dd + 1) r n else 0
                else 0))
  | 0, _, _, _, bs, _, _, _, _, _ => by simp [accByD]
  | rem + 1, d, hrem, b_hi, bs, hbs, hbhi, j, hj, n => by
    have h2d_le : 2 * d ≤ k := by omega
    have hhi_poly : polyFPS b_hi = boxFPS (k - 2 * d) d :=
      polyFPS_eq_of_prefixEq hbhi (fun m hm => boxFPS_eq_zero_of_gt (by omega))
    have hhi_pad : PrefixEq ((k - 2 * d) * d + (d / 2) * ((d + 1) / 2) + 1)
        (padZero ((k - 2 * d) * d + (d / 2) * ((d + 1) / 2) + 1) b_hi)
        (mulFPS (boxFPS (k - 2 * d) d) (boxFPS 0 (d - 0))) := by
      rw [Nat.sub_zero, boxFPS_zero_left, mulFPS_one_right]
      exact prefixEq_padZero hhi_poly
    have h1 := accForRSym_single_spec (k + 1) (2 * d) (-1) (by omega) d (k - 2 * d) 1
      (by omega) (by omega) (by simp) _ rfl (d / 2 + 1) 0 (by omega) _ bs (by omega)
      hhi_pad j (by omega) n
    simp only [pow_zero, Nat.zero_add] at h1
    rw [← sum_range_symm d (fun r => if k - 2 * d + 1 + r = j + 1 then (-1 : Int) * bNumTerm (k + 1) (2 * d) r n else 0)] at h1
    have h1_neg : ∑ r ∈ Finset.range (d + 1),
        (if k - 2 * d + 1 + r = j + 1 then (-1 : Int) * bNumTerm (k + 1) (2 * d) r n else 0) =
        -(∑ r ∈ Finset.range (d + 1),
          if k + 1 - 1 - 2 * d + 1 + r = j + 1 then bNumTerm (k + 1) (2 * d) r n else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have : k + 1 - 1 - 2 * d = k - 2 * d := by omega
      rw [this]; split_ifs <;> ring
    rw [h1_neg] at h1
    set bs1 := accForRSym d (k - 2 * d) 1 (-1) false (d / 2 + 1) 0 1
      (padZero ((k - 2 * d) * d + (d / 2) * ((d + 1) / 2) + 1) b_hi) bs
    have hbs1_len : bs1.length = k + 1 := by rw [accForRSym_length, hbs]
    unfold accByD
    dsimp only
    by_cases hlt1 : 2 * d < k
    · simp only [hlt1, ↓reduceIte]
      have hsucc1 : k - 1 - 2 * d + 1 = k - 2 * d := by omega
      have hbmid : PrefixEq ((k - 1 - 2 * d) * d + 1) (stepDownH (k - 1 - 2 * d) d b_hi)
          (boxFPS (k - 1 - 2 * d) d) :=
        prefixEq_stepDownH (k - 1 - 2 * d) d (by rwa [hsucc1])
      have hmid_poly : polyFPS (stepDownH (k - 1 - 2 * d) d b_hi) = boxFPS (k - 1 - 2 * d) d :=
        polyFPS_eq_of_prefixEq hbmid (fun m hm => boxFPS_eq_zero_of_gt (by omega))
      have hmid_pad : PrefixEq ((k - 1 - 2 * d) * d + (d / 2) * ((d + 1) / 2) + 1)
          (padZero ((k - 1 - 2 * d) * d + (d / 2) * ((d + 1) / 2) + 1) (stepDownH (k - 1 - 2 * d) d b_hi))
          (mulFPS (boxFPS (k - 1 - 2 * d) d) (boxFPS 0 (d - 0))) := by
        rw [Nat.sub_zero, boxFPS_zero_left, mulFPS_one_right]
        exact prefixEq_padZero hmid_poly
      have h2 := accForRSym_pair_spec k d (k - 1 - 2 * d) hlt1 rfl _ rfl (d / 2 + 1) 0
        (by omega) _ bs1 (by omega) hmid_pad j (by omega) n
      simp only [pow_zero, Nat.zero_add] at h2
      rw [Finset.sum_add_distrib,
        ← sum_range_symm d (fun r => if k - 1 - 2 * d + 1 + r = j + 1 then (1 : Int) * bNumTerm k (2 * d) r n else 0),
        ← sum_range_symm d (fun r => if k - 1 - 2 * d + 1 + r = j + 1 then (-1 : Int) * bNumTerm (k + 1) (2 * d + 1) r n else 0)] at h2
      have h2a : ∑ r ∈ Finset.range (d + 1),
          (if k - 1 - 2 * d + 1 + r = j + 1 then (1 : Int) * bNumTerm k (2 * d) r n else 0) =
          ∑ r ∈ Finset.range (d + 1),
            if k - 1 - 2 * d + 1 + r = j + 1 then bNumTerm k (2 * d) r n else 0 := by
        refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
      have h2b : ∑ r ∈ Finset.range (d + 1),
          (if k - 1 - 2 * d + 1 + r = j + 1 then (-1 : Int) * bNumTerm (k + 1) (2 * d + 1) r n else 0) =
          -(∑ r ∈ Finset.range (d + 1),
            if k + 1 - 1 - (2 * d + 1) + 1 + r = j + 1 then bNumTerm (k + 1) (2 * d + 1) r n else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have : k + 1 - 1 - (2 * d + 1) = k - 1 - 2 * d := by omega
        rw [this]; split_ifs <;> ring
      rw [h2a, h2b] at h2
      set bs2 := accForRSym d (k - 1 - 2 * d) 1 1 true (d / 2 + 1) 0 1
        (padZero ((k - 1 - 2 * d) * d + (d / 2) * ((d + 1) / 2) + 1) (stepDownH (k - 1 - 2 * d) d b_hi)) bs1
      have hbs2_len : bs2.length = k + 1 := by rw [accForRSym_length, hbs1_len]
      by_cases hlt2 : 2 * d + 1 < k
      · simp only [hlt2, ↓reduceIte]
        have hsucc2 : k - 2 - 2 * d + 1 = k - 1 - 2 * d := by omega
        have hblo : PrefixEq ((k - 2 - 2 * d) * d + 1)
            (stepDownH (k - 2 - 2 * d) d (stepDownH (k - 1 - 2 * d) d b_hi))
            (boxFPS (k - 2 - 2 * d) d) :=
          prefixEq_stepDownH (k - 2 - 2 * d) d (by rwa [hsucc2])
        have hlo_poly : polyFPS (stepDownH (k - 2 - 2 * d) d (stepDownH (k - 1 - 2 * d) d b_hi)) =
            boxFPS (k - 2 - 2 * d) d :=
          polyFPS_eq_of_prefixEq hblo (fun m hm => boxFPS_eq_zero_of_gt (by omega))
        have hlo_pad : PrefixEq ((k - 2 - 2 * d) * d + (d / 2) * ((d + 1) / 2) + 1)
            (padZero ((k - 2 - 2 * d) * d + (d / 2) * ((d + 1) / 2) + 1)
              (stepDownH (k - 2 - 2 * d) d (stepDownH (k - 1 - 2 * d) d b_hi)))
            (mulFPS (boxFPS (k - 2 - 2 * d) d) (boxFPS 0 (d - 0))) := by
          rw [Nat.sub_zero, boxFPS_zero_left, mulFPS_one_right]
          exact prefixEq_padZero hlo_poly
        have h3 := accForRSym_single_spec k (2 * d + 1) 1 hlt2 d (k - 2 - 2 * d) 3
          (by omega) (by omega) (by simp) _ rfl (d / 2 + 1) 0 (by omega) _ bs2
          (by omega) hlo_pad j (by omega) n
        simp only [pow_zero, Nat.zero_add] at h3
        rw [← sum_range_symm d (fun r => if k - 2 - 2 * d + 1 + r = j + 1 then (1 : Int) * bNumTerm k (2 * d + 1) r n else 0)] at h3
        have h3a : ∑ r ∈ Finset.range (d + 1),
            (if k - 2 - 2 * d + 1 + r = j + 1 then (1 : Int) * bNumTerm k (2 * d + 1) r n else 0) =
            ∑ r ∈ Finset.range (d + 1),
              if k - 1 - (2 * d + 1) + 1 + r = j + 1 then bNumTerm k (2 * d + 1) r n else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have : k - 1 - (2 * d + 1) = k - 2 - 2 * d := by omega
          rw [this]; split_ifs <;> simp
        rw [h3a] at h3
        cases rem with
        | zero => omega
        | succ rem' =>
          dsimp only
          have hbnext : PrefixEq ((k - 2 * (d + 1)) * (d + 1) + 1)
              (stepUpD (k - 2 - 2 * d) d (stepDownH (k - 2 - 2 * d) d (stepDownH (k - 1 - 2 * d) d b_hi)))
              (boxFPS (k - 2 * (d + 1)) (d + 1)) := by
            have heq : k - 2 * (d + 1) = k - 2 - 2 * d := by omega
            rw [heq]; exact prefixEq_stepUpD (k - 2 - 2 * d) d hblo
          set bs3 := accForRSym d (k - 2 - 2 * d) 3 1 false (d / 2 + 1) 0 1
            (padZero ((k - 2 - 2 * d) * d + (d / 2) * ((d + 1) / 2) + 1)
              (stepDownH (k - 2 - 2 * d) d (stepDownH (k - 1 - 2 * d) d b_hi))) bs2
          have hrec := accByD_spec k (rem' + 1) (d + 1) (by omega)
            (stepUpD (k - 2 - 2 * d) d (stepDownH (k - 2 - 2 * d) d (stepDownH (k - 1 - 2 * d) d b_hi)))
            bs3 (by rw [accForRSym_length, hbs2_len]) hbnext j hj n
          rw [hrec, h3, h2, h1, Finset.sum_range_succ' (n := rem' + 1)]
          simp only [Nat.add_zero, hlt1, hlt2, show 2 * d < k + 1 by omega,
            show 2 * d + 1 < k + 1 by omega, ↓reduceIte]
          have hreidx : ∑ t ∈ Finset.range (rem' + 1),
              ((if 2 * (d + 1 + t) < k then
                  ∑ r ∈ Finset.range (d + 1 + t + 1),
                    if k - 1 - 2 * (d + 1 + t) + 1 + r = j + 1 then bNumTerm k (2 * (d + 1 + t)) r n else 0
                else 0) +
               (if 2 * (d + 1 + t) + 1 < k then
                  ∑ r ∈ Finset.range (d + 1 + t + 1),
                    if k - 1 - (2 * (d + 1 + t) + 1) + 1 + r = j + 1 then bNumTerm k (2 * (d + 1 + t) + 1) r n else 0
                else 0) -
               (if 2 * (d + 1 + t) < k + 1 then
                  ∑ r ∈ Finset.range (d + 1 + t + 1),
                    if k + 1 - 1 - 2 * (d + 1 + t) + 1 + r = j + 1 then bNumTerm (k + 1) (2 * (d + 1 + t)) r n else 0
                else 0) -
               (if 2 * (d + 1 + t) + 1 < k + 1 then
                  ∑ r ∈ Finset.range (d + 1 + t + 1),
                    if k + 1 - 1 - (2 * (d + 1 + t) + 1) + 1 + r = j + 1 then bNumTerm (k + 1) (2 * (d + 1 + t) + 1) r n else 0
                else 0)) =
              ∑ t ∈ Finset.range (rem' + 1),
              ((if 2 * (d + (t + 1)) < k then
                  ∑ r ∈ Finset.range (d + (t + 1) + 1),
                    if k - 1 - 2 * (d + (t + 1)) + 1 + r = j + 1 then bNumTerm k (2 * (d + (t + 1))) r n else 0
                else 0) +
               (if 2 * (d + (t + 1)) + 1 < k then
                  ∑ r ∈ Finset.range (d + (t + 1) + 1),
                    if k - 1 - (2 * (d + (t + 1)) + 1) + 1 + r = j + 1 then bNumTerm k (2 * (d + (t + 1)) + 1) r n else 0
                else 0) -
               (if 2 * (d + (t + 1)) < k + 1 then
                  ∑ r ∈ Finset.range (d + (t + 1) + 1),
                    if k + 1 - 1 - 2 * (d + (t + 1)) + 1 + r = j + 1 then bNumTerm (k + 1) (2 * (d + (t + 1))) r n else 0
                else 0) -
               (if 2 * (d + (t + 1)) + 1 < k + 1 then
                  ∑ r ∈ Finset.range (d + (t + 1) + 1),
                    if k + 1 - 1 - (2 * (d + (t + 1)) + 1) + 1 + r = j + 1 then bNumTerm (k + 1) (2 * (d + (t + 1)) + 1) r n else 0
                else 0)) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [show d + 1 + t = d + (t + 1) by omega]
          rw [hreidx]; ring
      · simp only [hlt2, ↓reduceIte]
        have hrem0 : rem = 0 := by omega
        subst hrem0
        rw [Finset.sum_range_one]
        simp only [Nat.add_zero, hlt1, hlt2, show 2 * d < k + 1 by omega,
          show 2 * d + 1 < k + 1 by omega, ↓reduceIte]
        rw [h2, h1]; ring
    · simp only [hlt1, ↓reduceIte]
      have hrem0 : rem = 0 := by omega
      subst hrem0
      rw [Finset.sum_range_one]
      simp only [Nat.add_zero, hlt1, show ¬ 2 * d + 1 < k by omega,
        show 2 * d < k + 1 by omega, show ¬ 2 * d + 1 < k + 1 by omega, ↓reduceIte]
      rw [h1]; ring

theorem marginNumsList_length (k : Nat) : (marginNumsList k).length = k + 1 := by
  unfold marginNumsList
  rw [List.length_zipWith, List.length_range, accByD_length, List.length_replicate, Nat.min_self]

theorem marginNumsList_fst {k idx : Nat} (hidx : idx < k + 1) :
    ((marginNumsList k).getD idx (0, [])).1 = idx + 1 := by
  unfold marginNumsList
  set bs := accByD k (k / 2 + 1) 0 [1] (List.replicate (k + 1) ([], []))
  have hbs : bs.length = k + 1 := by rw [accByD_length, List.length_replicate]
  have hlt : idx < ((List.range (k + 1)).zipWith
      (fun idx p => (idx + 1, trimZeros (interleaveEvenOdd p.1 p.2))) bs).length := by
    rw [List.length_zipWith, List.length_range, hbs]; omega
  rw [getD_eq_getElem' hlt, List.getElem_zipWith, List.getElem_range]

theorem polyFPS_marginNumsList {k idx : Nat} (hidx : idx < k + 1) :
    polyFPS ((marginNumsList k).getD idx (0, [])).2 = marginNumFPS k (idx + 1) := by
  unfold marginNumsList
  set init : List (List Int × List Int) := List.replicate (k + 1) ([], [])
  set bs := accByD k (k / 2 + 1) 0 [1] init
  have hinit_len : init.length = k + 1 := List.length_replicate
  have hbs_len : bs.length = k + 1 := by rw [accByD_length, hinit_len]
  have hlt : idx < ((List.range (k + 1)).zipWith
      (fun idx p => (idx + 1, trimZeros (interleaveEvenOdd p.1 p.2))) bs).length := by
    rw [List.length_zipWith, List.length_range, hbs_len]; omega
  rw [getD_eq_getElem' hlt, List.getElem_zipWith]
  dsimp only
  rw [polyFPS_trimZeros]
  have hbf : polyFPS (interleaveEvenOdd bs[idx].1 bs[idx].2) = bucketFPS bs idx := by
    unfold bucketFPS
    rw [getD_eq_getElem' (by omega)]
  rw [hbf]
  funext n
  have hb0 : PrefixEq ((k - 2 * 0) * 0 + 1) [1] (boxFPS (k - 2 * 0) 0) := by
    rw [boxFPS_zero_right]
    refine ⟨rfl, fun i hi => ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  have hacc := accByD_spec k (k / 2 + 1) 0 (by omega) [1] init hinit_len hb0 idx hidx n
  have h0 : bucketFPS init idx n = 0 := by
    unfold bucketFPS init
    rw [getD_eq_getElem' (by simp; omega), List.getElem_replicate]
    simp [interleaveEvenOdd, interleaveOddOnly, polyFPS]
  rw [hacc, h0, zero_add]
  unfold marginNumFPS subFPS bNumForE
  rw [sum_range_even_odd k (k / 2 + 1) (by omega),
    sum_range_even_odd (k + 1) (k / 2 + 1) (by omega),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hd0 : (0 + d) = d := Nat.zero_add d
  have hdiv1 : 2 * d / 2 = d := by omega
  have hdiv2 : (2 * d + 1) / 2 = d := by omega
  simp only [hd0, hdiv1, hdiv2]
  ring

/-- Exact contribution of index `dd` (`A ∈ {2*dd, 2*dd + 1}`) to bucket `E` of `marginNumFPS k E`. -/
def dStepBucketFPS (k dd E : Nat) : FPS := fun n =>
  (if 2 * dd < k then
    ∑ r ∈ Finset.range (dd + 1), if k - 1 - 2 * dd + 1 + r = E then bNumTerm k (2 * dd) r n else 0
  else 0) +
  (if 2 * dd + 1 < k then
    ∑ r ∈ Finset.range (dd + 1), if k - 1 - (2 * dd + 1) + 1 + r = E then bNumTerm k (2 * dd + 1) r n else 0
  else 0) -
  (if 2 * dd < k + 1 then
    ∑ r ∈ Finset.range (dd + 1), if k + 1 - 1 - 2 * dd + 1 + r = E then bNumTerm (k + 1) (2 * dd) r n else 0
  else 0) -
  (if 2 * dd + 1 < k + 1 then
    ∑ r ∈ Finset.range (dd + 1), if k + 1 - 1 - (2 * dd + 1) + 1 + r = E then bNumTerm (k + 1) (2 * dd + 1) r n else 0
  else 0)

theorem sum_dStepBucketFPS_eq_marginNumFPS (k E n : Nat) :
    ∑ dd ∈ Finset.range (k / 2 + 1), dStepBucketFPS k dd E n = marginNumFPS k E n := by
  unfold marginNumFPS subFPS bNumForE dStepBucketFPS
  rw [sum_range_even_odd k (k / 2 + 1) (by omega),
    sum_range_even_odd (k + 1) (k / 2 + 1) (by omega),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun dd _ => ?_
  have h1 : 2 * dd / 2 = dd := by omega
  have h2 : (2 * dd + 1) / 2 = dd := by omega
  simp only [h1, h2]
  ring

/-- One single `d`-step returning `(b_next, bs_out)` for sharded kernel verification. -/
def accByDStep (k d : Nat) (b_hi : List Int) (bs : List (List Int × List Int)) :
    List Int × List (List Int × List Int) :=
  let h_hi := k - 2 * d
  let L_hi := h_hi * d + (d / 2) * ((d + 1) / 2) + 1
  let bs1 := accForRSym d h_hi 1 (-1) false (d / 2 + 1) 0 1 (padZero L_hi b_hi) bs
  if 2 * d < k then
    let h_mid := k - 1 - 2 * d
    let b_mid := stepDownH h_mid d b_hi
    let L_mid := h_mid * d + (d / 2) * ((d + 1) / 2) + 1
    let bs2 := accForRSym d h_mid 1 1 true (d / 2 + 1) 0 1 (padZero L_mid b_mid) bs1
    if 2 * d + 1 < k then
      let h_lo := k - 2 - 2 * d
      let b_lo := stepDownH h_lo d b_mid
      let L_lo := h_lo * d + (d / 2) * ((d + 1) / 2) + 1
      let bs3 := accForRSym d h_lo 3 1 false (d / 2 + 1) 0 1 (padZero L_lo b_lo) bs2
      (stepUpD h_lo d b_lo, bs3)
    else ([], bs2)
  else ([], bs1)

/-- Run `rem` consecutive `d`-steps starting from `(d, b_hi, bs)`. -/
def accByDChunk (k : Nat) :
    Nat → Nat → List Int → List (List Int × List Int) → List Int × List (List Int × List Int)
  | 0, _, b_hi, bs => (b_hi, bs)
  | rem + 1, d, b_hi, bs =>
    let res := accByDStep k d b_hi bs
    accByDChunk k rem (d + 1) res.1 res.2

private lemma accByDStep_spec (k d : Nat) (h2d : 2 * d ≤ k)
    (b_hi : List Int) (bs : List (List Int × List Int))
    (hbs : bs.length = k + 1)
    (hbhi : PrefixEq ((k - 2 * d) * d + 1) b_hi (boxFPS (k - 2 * d) d)) :
    (accByDStep k d b_hi bs).2.length = k + 1 ∧
    (2 * (d + 1) ≤ k →
      PrefixEq ((k - 2 * (d + 1)) * (d + 1) + 1) (accByDStep k d b_hi bs).1
        (boxFPS (k - 2 * (d + 1)) (d + 1))) ∧
    (∀ j < k + 1, ∀ n,
      bucketFPS (accByDStep k d b_hi bs).2 j n = bucketFPS bs j n + dStepBucketFPS k d (j + 1) n) := by
  have hhi_poly : polyFPS b_hi = boxFPS (k - 2 * d) d :=
    polyFPS_eq_of_prefixEq hbhi (fun m hm => boxFPS_eq_zero_of_gt (by omega))
  have hhi_pad : PrefixEq ((k - 2 * d) * d + (d / 2) * ((d + 1) / 2) + 1)
      (padZero ((k - 2 * d) * d + (d / 2) * ((d + 1) / 2) + 1) b_hi)
      (mulFPS (boxFPS (k - 2 * d) d) (boxFPS 0 (d - 0))) := by
    rw [Nat.sub_zero, boxFPS_zero_left, mulFPS_one_right]
    exact prefixEq_padZero hhi_poly
  set bs1 := accForRSym d (k - 2 * d) 1 (-1) false (d / 2 + 1) 0 1
    (padZero ((k - 2 * d) * d + (d / 2) * ((d + 1) / 2) + 1) b_hi) bs
  have hbs1_len : bs1.length = k + 1 := by rw [accForRSym_length, hbs]
  have h1 : ∀ j < k + 1, ∀ n, bucketFPS bs1 j n = bucketFPS bs j n -
      ∑ r ∈ Finset.range (d + 1),
        if k + 1 - 1 - 2 * d + 1 + r = j + 1 then bNumTerm (k + 1) (2 * d) r n else 0 := by
    intro j hj n
    have h := accForRSym_single_spec (k + 1) (2 * d) (-1) (by omega) d (k - 2 * d) 1
      (by omega) (by omega) (by simp) _ rfl (d / 2 + 1) 0 (by omega) _ bs (by omega)
      hhi_pad j (by omega) n
    simp only [pow_zero, Nat.zero_add] at h
    rw [← sum_range_symm d (fun r => if k - 2 * d + 1 + r = j + 1 then (-1 : Int) * bNumTerm (k + 1) (2 * d) r n else 0)] at h
    have hneg : ∑ r ∈ Finset.range (d + 1),
        (if k - 2 * d + 1 + r = j + 1 then (-1 : Int) * bNumTerm (k + 1) (2 * d) r n else 0) =
        -(∑ r ∈ Finset.range (d + 1),
          if k + 1 - 1 - 2 * d + 1 + r = j + 1 then bNumTerm (k + 1) (2 * d) r n else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have : k + 1 - 1 - 2 * d = k - 2 * d := by omega
      rw [this]; split_ifs <;> ring
    rw [hneg] at h; unfold bs1; linarith
  unfold accByDStep
  dsimp only
  by_cases hlt1 : 2 * d < k
  · simp only [hlt1, ↓reduceIte]
    have hsucc1 : k - 1 - 2 * d + 1 = k - 2 * d := by omega
    have hbmid : PrefixEq ((k - 1 - 2 * d) * d + 1) (stepDownH (k - 1 - 2 * d) d b_hi)
        (boxFPS (k - 1 - 2 * d) d) :=
      prefixEq_stepDownH (k - 1 - 2 * d) d (by rwa [hsucc1])
    have hmid_poly : polyFPS (stepDownH (k - 1 - 2 * d) d b_hi) = boxFPS (k - 1 - 2 * d) d :=
      polyFPS_eq_of_prefixEq hbmid (fun m hm => boxFPS_eq_zero_of_gt (by omega))
    have hmid_pad : PrefixEq ((k - 1 - 2 * d) * d + (d / 2) * ((d + 1) / 2) + 1)
        (padZero ((k - 1 - 2 * d) * d + (d / 2) * ((d + 1) / 2) + 1) (stepDownH (k - 1 - 2 * d) d b_hi))
        (mulFPS (boxFPS (k - 1 - 2 * d) d) (boxFPS 0 (d - 0))) := by
      rw [Nat.sub_zero, boxFPS_zero_left, mulFPS_one_right]
      exact prefixEq_padZero hmid_poly
    set bs2 := accForRSym d (k - 1 - 2 * d) 1 1 true (d / 2 + 1) 0 1
      (padZero ((k - 1 - 2 * d) * d + (d / 2) * ((d + 1) / 2) + 1) (stepDownH (k - 1 - 2 * d) d b_hi)) bs1
    have hbs2_len : bs2.length = k + 1 := by rw [accForRSym_length, hbs1_len]
    have h2 : ∀ j < k + 1, ∀ n, bucketFPS bs2 j n = bucketFPS bs1 j n +
        (∑ r ∈ Finset.range (d + 1), if k - 1 - 2 * d + 1 + r = j + 1 then bNumTerm k (2 * d) r n else 0) -
        (∑ r ∈ Finset.range (d + 1), if k + 1 - 1 - (2 * d + 1) + 1 + r = j + 1 then bNumTerm (k + 1) (2 * d + 1) r n else 0) := by
      intro j hj n
      have h := accForRSym_pair_spec k d (k - 1 - 2 * d) hlt1 rfl _ rfl (d / 2 + 1) 0
        (by omega) _ bs1 (by omega) hmid_pad j (by omega) n
      simp only [pow_zero, Nat.zero_add] at h
      rw [Finset.sum_add_distrib,
        ← sum_range_symm d (fun r => if k - 1 - 2 * d + 1 + r = j + 1 then (1 : Int) * bNumTerm k (2 * d) r n else 0),
        ← sum_range_symm d (fun r => if k - 1 - 2 * d + 1 + r = j + 1 then (-1 : Int) * bNumTerm (k + 1) (2 * d + 1) r n else 0)] at h
      have h2a : ∑ r ∈ Finset.range (d + 1),
          (if k - 1 - 2 * d + 1 + r = j + 1 then (1 : Int) * bNumTerm k (2 * d) r n else 0) =
          ∑ r ∈ Finset.range (d + 1),
            if k - 1 - 2 * d + 1 + r = j + 1 then bNumTerm k (2 * d) r n else 0 := by
        refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
      have h2b : ∑ r ∈ Finset.range (d + 1),
          (if k - 1 - 2 * d + 1 + r = j + 1 then (-1 : Int) * bNumTerm (k + 1) (2 * d + 1) r n else 0) =
          -(∑ r ∈ Finset.range (d + 1),
            if k + 1 - 1 - (2 * d + 1) + 1 + r = j + 1 then bNumTerm (k + 1) (2 * d + 1) r n else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have : k + 1 - 1 - (2 * d + 1) = k - 1 - 2 * d := by omega
        rw [this]; split_ifs <;> ring
      rw [h2a, h2b] at h; unfold bs2; linarith
    by_cases hlt2 : 2 * d + 1 < k
    · simp only [hlt2, ↓reduceIte]
      have hsucc2 : k - 2 - 2 * d + 1 = k - 1 - 2 * d := by omega
      have hblo : PrefixEq ((k - 2 - 2 * d) * d + 1)
          (stepDownH (k - 2 - 2 * d) d (stepDownH (k - 1 - 2 * d) d b_hi))
          (boxFPS (k - 2 - 2 * d) d) :=
        prefixEq_stepDownH (k - 2 - 2 * d) d (by rwa [hsucc2])
      have hlo_poly : polyFPS (stepDownH (k - 2 - 2 * d) d (stepDownH (k - 1 - 2 * d) d b_hi)) =
          boxFPS (k - 2 - 2 * d) d :=
        polyFPS_eq_of_prefixEq hblo (fun m hm => boxFPS_eq_zero_of_gt (by omega))
      have hlo_pad : PrefixEq ((k - 2 - 2 * d) * d + (d / 2) * ((d + 1) / 2) + 1)
          (padZero ((k - 2 - 2 * d) * d + (d / 2) * ((d + 1) / 2) + 1)
            (stepDownH (k - 2 - 2 * d) d (stepDownH (k - 1 - 2 * d) d b_hi)))
          (mulFPS (boxFPS (k - 2 - 2 * d) d) (boxFPS 0 (d - 0))) := by
        rw [Nat.sub_zero, boxFPS_zero_left, mulFPS_one_right]
        exact prefixEq_padZero hlo_poly
      refine ⟨by rw [accForRSym_length, hbs2_len], ?_, ?_⟩
      · intro _
        have heq : k - 2 * (d + 1) = k - 2 - 2 * d := by omega
        rw [heq]; exact prefixEq_stepUpD (k - 2 - 2 * d) d hblo
      · intro j hj n
        have h3 := accForRSym_single_spec k (2 * d + 1) 1 hlt2 d (k - 2 - 2 * d) 3
          (by omega) (by omega) (by simp) _ rfl (d / 2 + 1) 0 (by omega) _ bs2
          (by omega) hlo_pad j (by omega) n
        simp only [pow_zero, Nat.zero_add] at h3
        rw [← sum_range_symm d (fun r => if k - 2 - 2 * d + 1 + r = j + 1 then (1 : Int) * bNumTerm k (2 * d + 1) r n else 0)] at h3
        have h3a : ∑ r ∈ Finset.range (d + 1),
            (if k - 2 - 2 * d + 1 + r = j + 1 then (1 : Int) * bNumTerm k (2 * d + 1) r n else 0) =
            ∑ r ∈ Finset.range (d + 1),
              if k - 1 - (2 * d + 1) + 1 + r = j + 1 then bNumTerm k (2 * d + 1) r n else 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have : k - 1 - (2 * d + 1) = k - 2 - 2 * d := by omega
          rw [this]; split_ifs <;> simp
        rw [h3a] at h3
        have hh1 := h1 j hj n
        have hh2 := h2 j hj n
        unfold dStepBucketFPS
        simp only [hlt1, hlt2, show 2 * d < k + 1 by omega, show 2 * d + 1 < k + 1 by omega, ↓reduceIte]
        change bucketFPS (accForRSym d (k - 2 - 2 * d) 3 1 false (d / 2 + 1) 0 1
          (padZero ((k - 2 - 2 * d) * d + d / 2 * ((d + 1) / 2) + 1)
            (stepDownH (k - 2 - 2 * d) d (stepDownH (k - 1 - 2 * d) d b_hi))) bs2) j n = _
        linarith
    · simp only [hlt2, ↓reduceIte]
      refine ⟨hbs2_len, fun h => by omega, fun j hj n => ?_⟩
      have hh1 := h1 j hj n
      have hh2 := h2 j hj n
      unfold dStepBucketFPS
      simp only [hlt1, hlt2, show 2 * d < k + 1 by omega, show 2 * d + 1 < k + 1 by omega, ↓reduceIte]
      change bucketFPS bs2 j n = _
      linarith
  · simp only [hlt1, ↓reduceIte]
    refine ⟨hbs1_len, fun h => by omega, fun j hj n => ?_⟩
    have hh1 := h1 j hj n
    unfold dStepBucketFPS
    simp only [hlt1, show ¬ 2 * d + 1 < k by omega, show 2 * d < k + 1 by omega,
      show ¬ 2 * d + 1 < k + 1 by omega, ↓reduceIte]
    change bucketFPS bs1 j n = _
    linarith

theorem accByDChunk_spec (k : Nat) :
    ∀ (rem d : Nat) (hrem : d + rem ≤ k / 2 + 1) (b_hi : List Int) (bs : List (List Int × List Int)),
      bs.length = k + 1 →
      (2 * d ≤ k → PrefixEq ((k - 2 * d) * d + 1) b_hi (boxFPS (k - 2 * d) d)) →
      (accByDChunk k rem d b_hi bs).2.length = k + 1 ∧
      (2 * (d + rem) ≤ k →
        PrefixEq ((k - 2 * (d + rem)) * (d + rem) + 1) (accByDChunk k rem d b_hi bs).1
          (boxFPS (k - 2 * (d + rem)) (d + rem))) ∧
      (∀ j < k + 1, ∀ n,
        bucketFPS (accByDChunk k rem d b_hi bs).2 j n =
          bucketFPS bs j n + ∑ t ∈ Finset.range rem, dStepBucketFPS k (d + t) (j + 1) n)
  | 0, d, _, b_hi, bs, hbs, hbhi => by
    simp only [accByDChunk, Finset.range_zero, Finset.sum_empty, add_zero]
    exact ⟨hbs, hbhi, fun _ _ _ => trivial⟩
  | rem + 1, d, hrem, b_hi, bs, hbs, hbhi => by
    have h2d : 2 * d ≤ k := by omega
    unfold accByDChunk
    rcases accByDStep_spec k d h2d b_hi bs hbs (hbhi h2d) with ⟨hlen1, hb1, hfps1⟩
    rcases accByDChunk_spec k rem (d + 1) (by omega)
      (accByDStep k d b_hi bs).1 (accByDStep k d b_hi bs).2 hlen1 hb1 with ⟨hlen2, hb2, hfps2⟩
    refine ⟨hlen2, ?_, ?_⟩
    · intro hle
      have heq : d + 1 + rem = d + (rem + 1) := by omega
      rw [← heq]
      exact hb2 (by omega)
    · intro j hj n
      rw [hfps2 j hj n, hfps1 j hj n, Finset.sum_range_succ' (n := rem)]
      simp only [Nat.add_zero]
      have hreidx : ∑ t ∈ Finset.range rem, dStepBucketFPS k (d + 1 + t) (j + 1) n =
          ∑ t ∈ Finset.range rem, dStepBucketFPS k (d + (t + 1)) (j + 1) n := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [show d + 1 + t = d + (t + 1) by omega]
      rw [hreidx]; ring

theorem marginRatio_eq_sum (k n : Nat) :
    marginRatio k n = ∑ idx ∈ Finset.range (k + 1),
      div1Minus (2 * (idx + 1)) (marginNumFPS k (idx + 1)) n := by
  have hsplit : ∀ (H M : Nat), H ≤ M →
      bRatioFPS H n = ∑ idx ∈ Finset.range M, div1Minus (2 * (idx + 1)) (bNumForE H (idx + 1)) n := by
    intro H M hHM
    unfold bRatioFPS bNumForE
    have hdiv_sum : ∀ (idx : Nat),
        div1Minus (2 * (idx + 1))
          (fun m => ∑ A ∈ Finset.range H, ∑ r ∈ Finset.range (A / 2 + 1),
            if H - 1 - A + 1 + r = idx + 1 then bNumTerm H A r m else 0) n =
        ∑ A ∈ Finset.range H, ∑ r ∈ Finset.range (A / 2 + 1),
          if H - 1 - A + 1 + r = idx + 1 then div1Minus (2 * (idx + 1)) (bNumTerm H A r) n else 0 := by
      intro idx
      unfold div1Minus
      rw [mulFPS_finset_sum_right]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [mulFPS_finset_sum_right]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs with hE
      · rfl
      · exact congrFun (mulFPS_zero_right _) n
    simp_rw [hdiv_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hA' : A < H := Finset.mem_range.mp hA
    have hr' : r ≤ A / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hE_ge : 1 ≤ H - 1 - A + 1 + r := by omega
    have hE_le : H - 1 - A + 1 + r ≤ M := by omega
    rw [Finset.sum_eq_single (H - 1 - A + 1 + r - 1)]
    · have h1 : H - 1 - A + 1 + r - 1 + 1 = H - 1 - A + 1 + r := by omega
      rw [h1]
      simp
    · intro idx _ hne
      have hne' : ¬ H - 1 - A + 1 + r = idx + 1 := by omega
      simp [hne']
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  unfold marginRatio subFPS marginNumFPS
  rw [hsplit k (k + 1) (by omega), hsplit (k + 1) (k + 1) (Nat.le_refl _), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [div1Minus_sub]
  rfl

/-- Evaluate `marginRatio k` on prefix `0 .. Y - 1` directly from `marginNumsList k`. -/
def evalMarginRatio (nums : List (Nat × List Int)) (Y : Nat) : List Int :=
  nums.foldl (fun acc p => addList acc (div1MinusList (2 * p.1) (padZero Y p.2)))
    (List.replicate Y 0)

theorem prefixEq_evalMarginRatio (k Y : Nat) :
    PrefixEq Y (evalMarginRatio (marginNumsList k) Y) (marginRatio k) := by
  have hfold : ∀ (L : List (Nat × List Int)) (acc : List Int) (f : FPS),
      (∀ p ∈ L, 1 ≤ p.1) → PrefixEq Y acc f →
      PrefixEq Y (L.foldl (fun a p => addList a (div1MinusList (2 * p.1) (padZero Y p.2))) acc)
        (fun n => f n + (L.map (fun p => div1Minus (2 * p.1) (polyFPS p.2) n)).sum) := by
    intro L
    induction L with
    | nil =>
      intro acc f _ hacc
      simpa using hacc
    | cons p rest ih =>
      intro acc f hall hacc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hp1 : 1 ≤ p.1 := hall p (by simp)
      have hterm : PrefixEq Y (div1MinusList (2 * p.1) (padZero Y p.2))
          (div1Minus (2 * p.1) (polyFPS p.2)) :=
        prefixEq_div1MinusList (by omega) (prefixEq_padZero rfl)
      have hacc' := prefixEq_addList hacc hterm
      have hres := ih _ _ (fun q hq => hall q (List.mem_cons_of_mem p hq)) hacc'
      refine ⟨hres.1, fun i hi => ?_⟩
      rw [hres.2 i hi]
      dsimp only; unfold addFPS; ring
  have hinit : PrefixEq Y (List.replicate Y 0) zeroFPS :=
    ⟨List.length_replicate, fun i hi => by
      rw [getD_eq_getElem_int (by simp; omega), List.getElem_replicate]; rfl⟩
  have hall : ∀ p ∈ marginNumsList k, 1 ≤ p.1 := by
    intro p hp
    rw [List.mem_iff_getElem] at hp
    rcases hp with ⟨idx, hidx, rfl⟩
    have hidx' : idx < k + 1 := by rw [marginNumsList_length] at hidx; exact hidx
    have hf := marginNumsList_fst hidx'
    rw [getD_eq_getElem' hidx] at hf
    omega
  have hmain := hfold (marginNumsList k) (List.replicate Y 0) zeroFPS hall hinit
  unfold evalMarginRatio
  refine ⟨hmain.1, fun i hi => ?_⟩
  rw [hmain.2 i hi, marginRatio_eq_sum k i]
  simp only [zeroFPS, zero_add]
  have hlen : (marginNumsList k).length = k + 1 := marginNumsList_length k
  have hsum_eq : ∀ (xs : List (Nat × List Int)) (m : Nat), xs.length = m →
      (xs.map (fun p => div1Minus (2 * p.1) (polyFPS p.2) i)).sum =
      ∑ idx ∈ Finset.range m,
        div1Minus (2 * (xs.getD idx (0, [])).1) (polyFPS (xs.getD idx (0, [])).2) i := by
    intro xs m hm
    rw [sum_range_eq_list_sum]
    congr 1
    apply List.ext_getElem (by simp [hm])
    intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_range]
    rw [getD_eq_getElem' (by simp at hj1; exact hj1)]
  rw [hsum_eq (marginNumsList k) (k + 1) hlen]
  refine Finset.sum_congr rfl fun idx hidx => ?_
  have hidx' : idx < k + 1 := Finset.mem_range.mp hidx
  rw [marginNumsList_fst hidx', polyFPS_marginNumsList hidx']

/-! ## Section 5: Periodic folding, cyclic shifts, block differences, and scans -/

def rotateLeft (s : Nat) (xs : List Int) : List Int :=
  if xs.isEmpty then []
  else
    let r := s % xs.length
    xs.drop r ++ xs.take r

lemma rotateLeft_length (s : Nat) (xs : List Int) : (rotateLeft s xs).length = xs.length := by
  unfold rotateLeft
  cases xs with
  | nil => rfl
  | cons x tl =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_append,
      List.length_drop, List.length_take]
    have hlt : s % (x :: tl).length < (x :: tl).length := Nat.mod_lt _ (by simp)
    omega

lemma getD_rotateLeft {s : Nat} {xs : List Int} (hne : xs ≠ []) {i : Nat} (hi : i < xs.length) :
    (rotateLeft s xs).getD i 0 = xs.getD ((i + s) % xs.length) 0 := by
  have hpos : 0 < xs.length := List.length_pos_of_ne_nil hne
  have his : xs.isEmpty = false := by cases xs <;> simp_all
  unfold rotateLeft
  simp only [his, Bool.false_eq_true, ↓reduceIte]
  set r := s % xs.length
  have hr : r < xs.length := Nat.mod_lt s hpos
  have hlen : (xs.drop r ++ xs.take r).length = xs.length := by
    rw [List.length_append, List.length_drop, List.length_take]; omega
  rw [getD_eq_getElem_int (by omega)]
  by_cases h1 : i < xs.length - r
  · have hlt_d : i < (xs.drop r).length := by rw [List.length_drop]; omega
    rw [List.getElem_append_left hlt_d, List.getElem_drop,
      getD_eq_getElem_int (Nat.mod_lt _ hpos)]
    congr 1
    have hmod : (i + s) % xs.length = (i + r) % xs.length := by
      dsimp only [r]; simp [Nat.add_mod]
    rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega
  · have hge_d : (xs.drop r).length ≤ i := by rw [List.length_drop]; omega
    rw [List.getElem_append_right hge_d, List.getElem_take,
      getD_eq_getElem_int (Nat.mod_lt _ hpos)]
    congr 1
    have hmod : (i + s) % xs.length = (i + r) % xs.length := by
      dsimp only [r]; simp [Nat.add_mod]
    have hsub : i - (xs.drop r).length = i + r - xs.length := by rw [List.length_drop]; omega
    rw [hsub, hmod]
    have hge : xs.length ≤ i + r := by omega
    have hlt2 : i + r - xs.length < xs.length := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]

def cycMul1Minus (a : Nat) (xs : List Int) : List Int :=
  if xs.isEmpty then []
  else
    let L := xs.length
    let r := (L - a % L) % L
    subList xs (rotateLeft r xs)

lemma cycMul1Minus_length (a : Nat) (xs : List Int) : (cycMul1Minus a xs).length = xs.length := by
  unfold cycMul1Minus
  cases xs with
  | nil => rfl
  | cons x tl =>
    simp [subList_length, rotateLeft_length]

lemma getD_cycMul1Minus {a : Nat} {xs : List Int} (hne : xs ≠ []) {i : Nat} (hi : i < xs.length) :
    (cycMul1Minus a xs).getD i 0 =
      xs.getD i 0 - xs.getD ((i + xs.length - a % xs.length) % xs.length) 0 := by
  have hpos : 0 < xs.length := List.length_pos_of_ne_nil hne
  have his : xs.isEmpty = false := by cases xs <;> simp_all
  unfold cycMul1Minus
  simp only [his, Bool.false_eq_true, ↓reduceIte]
  have hsub := congrFun (polyFPS_subList xs (rotateLeft ((xs.length - a % xs.length) % xs.length) xs)) i
  unfold polyFPS subFPS at hsub
  dsimp only at hsub
  rw [hsub, getD_rotateLeft hne hi]
  congr 2
  have hmod : a % xs.length < xs.length := Nat.mod_lt a hpos
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  congr 1; omega

/-- Fold `v` modulo `per` by chunking into slices of length `per` and summing. -/
def periodFoldGo (per : Nat) (fuel : Nat) (v : List Int) (acc : List Int) : List Int :=
  match fuel, v with
  | 0, _ => acc
  | _, [] => acc
  | fuel + 1, _ =>
    periodFoldGo per fuel (v.drop per) (addList acc (v.take per))

def periodFold (per : Nat) (v : List Int) : List Int :=
  if per = 0 then []
  else periodFoldGo per (v.length + 1) v (List.replicate per 0)

lemma periodFoldGo_length {per : Nat} (hper : 1 ≤ per) :
    ∀ (fuel : Nat) (v acc : List Int), acc.length = per →
      (periodFoldGo per fuel v acc).length = per
  | 0, _, _, h => h
  | _ + 1, [], _, h => h
  | fuel + 1, x :: xs, acc, h => by
    unfold periodFoldGo
    apply periodFoldGo_length hper fuel
    rw [addList_length, h, List.length_take]
    omega

lemma periodFold_length {per : Nat} (hper : 1 ≤ per) (v : List Int) :
    (periodFold per v).length = per := by
  unfold periodFold
  have hne : per ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  exact periodFoldGo_length hper (v.length + 1) v (List.replicate per 0) List.length_replicate

private lemma periodFoldGo_getD {per : Nat} (hper : 1 ≤ per) :
    ∀ (fuel : Nat) (v acc : List Int), v.length ≤ fuel → acc.length = per →
      ∀ r < per, (periodFoldGo per fuel v acc).getD r 0 =
        acc.getD r 0 + ∑ i ∈ (Finset.range v.length).filter (fun i => i % per = r), v.getD i 0
  | 0, v, acc, hlen, _, r, _ => by
    have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hv; simp [periodFoldGo]
  | fuel + 1, [], acc, _, _, r, _ => by simp [periodFoldGo]
  | fuel + 1, x :: xs, acc, hlen, hacc, r, hr => by
    unfold periodFoldGo
    have hdrop_len : ((x :: xs).drop per).length ≤ fuel := by
      rw [List.length_drop]; simp at hlen ⊢; omega
    have hacc' : (addList acc ((x :: xs).take per)).length = per := by
      rw [addList_length, hacc, List.length_take]; omega
    rw [periodFoldGo_getD hper fuel ((x :: xs).drop per) (addList acc ((x :: xs).take per))
      hdrop_len hacc' r hr]
    have hadd := congrFun (polyFPS_addList acc ((x :: xs).take per)) r
    unfold polyFPS addFPS at hadd
    dsimp only at hadd
    rw [hadd]
    have htk : ((x :: xs).take per).getD r 0 =
        if r < (x :: xs).length then (x :: xs).getD r 0 else 0 := by
      by_cases hlt : r < (x :: xs).length
      · have h1 : r < ((x :: xs).take per).length := by rw [List.length_take]; omega
        rw [if_pos hlt, getD_eq_getElem_int h1, List.getElem_take, ← getD_eq_getElem_int hlt]
      · rw [if_neg hlt, getD_eq_zero_of_ge (by rw [List.length_take]; omega)]
    rw [htk]
    -- Split Finset.range (x :: xs).length into i < per and per ≤ i
    set v := x :: xs
    have hsplit : ∑ i ∈ (Finset.range v.length).filter (fun i => i % per = r), v.getD i 0 =
        (if r < v.length then v.getD r 0 else 0) +
        ∑ j ∈ (Finset.range (v.drop per).length).filter (fun j => j % per = r),
          (v.drop per).getD j 0 := by
      have hunion : (Finset.range v.length).filter (fun i => i % per = r) =
          ((Finset.range v.length).filter (fun i => i % per = r ∧ i < per)) ∪
          ((Finset.range v.length).filter (fun i => i % per = r ∧ per ≤ i)) := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
      have hdisj : Disjoint
          ((Finset.range v.length).filter (fun i => i % per = r ∧ i < per))
          ((Finset.range v.length).filter (fun i => i % per = r ∧ per ≤ i)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj]
      congr 1
      · by_cases hlt : r < v.length
        · rw [if_pos hlt, Finset.sum_eq_single r]
          · intro i hi hne
            simp only [Finset.mem_filter, Finset.mem_range] at hi
            rw [Nat.mod_eq_of_lt hi.2.2] at hi
            exact absurd hi.2.1 hne
          · intro hnot
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, Nat.mod_eq_of_lt hr, hr⟩) hnot
        · rw [if_neg hlt]
          refine Finset.sum_eq_zero fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_range] at hi
          rw [Nat.mod_eq_of_lt hi.2.2] at hi; omega
      · symm
        refine Finset.sum_bij (fun j _ => j + per) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_range, List.length_drop] at hj ⊢
          exact ⟨by omega, by rw [Nat.add_mod_right]; exact hj.2, by omega⟩
        · intro j₁ _ j₂ _ h; omega
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_range, List.length_drop] at hi ⊢
          refine ⟨i - per, ⟨by omega, ?_⟩, by omega⟩
          have h1 : (i - per + per) % per = i % per := by rw [Nat.sub_add_cancel hi.2.2]
          rw [Nat.add_mod_right] at h1; omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hj
          have hj1 : j < (v.drop per).length := hj.1
          have hj2 : j + per < v.length := by rw [List.length_drop] at hj1; omega
          rw [getD_eq_getElem_int hj1, List.getElem_drop, getD_eq_getElem_int hj2]
          congr 1; omega
    rw [hsplit]; ring

theorem getD_periodFold {per : Nat} (hper : 1 ≤ per) (v : List Int) {r : Nat} (hr : r < per) :
    (periodFold per v).getD r 0 =
      ∑ i ∈ (Finset.range v.length).filter (fun i => i % per = r), v.getD i 0 := by
  unfold periodFold
  have hne : per ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  rw [periodFoldGo_getD hper (v.length + 1) v (List.replicate per 0) (by omega)
    List.length_replicate r hr]
  rw [getD_eq_getElem_int (by simp; omega), List.getElem_replicate, zero_add]

/-- Repeat `xs` cyclically to exact length `L`. -/
def repeatToLenGo (xs : List Int) : Nat → List Int → List Int
  | 0, _ => []
  | rem + 1, [] =>
    match xs with
    | [] => List.replicate (rem + 1) 0
    | y :: ys => y :: repeatToLenGo xs rem ys
  | rem + 1, y :: ys => y :: repeatToLenGo xs rem ys

def repeatToLen (L : Nat) (xs : List Int) : List Int :=
  repeatToLenGo xs L xs

lemma repeatToLenGo_length (xs : List Int) :
    ∀ (rem : Nat) (cur : List Int), (repeatToLenGo xs rem cur).length = rem
  | 0, _ => rfl
  | rem + 1, [] => by
    unfold repeatToLenGo
    cases xs with
    | nil => simp
    | cons y ys => simp [repeatToLenGo_length (y :: ys) rem ys]
  | rem + 1, y :: ys => by simp [repeatToLenGo, repeatToLenGo_length xs rem ys]

lemma repeatToLen_length (L : Nat) (xs : List Int) : (repeatToLen L xs).length = L :=
  repeatToLenGo_length xs L xs

private lemma repeatToLenGo_getD {xs : List Int} (hne : xs ≠ []) :
    ∀ (rem : Nat) (k : Nat) (cur : List Int),
      cur = xs.drop k → k ≤ xs.length →
      ∀ i < rem, (repeatToLenGo xs rem cur).getD i 0 = xs.getD ((k + i) % xs.length) 0
  | 0, _, _, _, _, _, hi => by omega
  | rem + 1, k, cur, hcur, hk, i, hi => by
    have hpos : 0 < xs.length := List.length_pos_of_ne_nil hne
    cases cur with
    | nil =>
      have hk_eq : k = xs.length := by
        have := congrArg List.length hcur; simp at this; omega
      subst hk_eq
      cases hxs : xs with
      | nil => exact absurd hxs hne
      | cons y ys =>
        unfold repeatToLenGo
        cases i with
        | zero =>
          simp only [Nat.add_zero, Nat.mod_self, List.getD_cons_zero]
        | succ i =>
          simp only [List.getD_cons_succ]
          have hcur' : ys = (y :: ys).drop 1 := rfl
          have hrec := repeatToLenGo_getD (xs := y :: ys) (by simp) rem 1 ys hcur' (by simp) i (by omega)
          rw [hrec]
          congr 1
          have h1 : (y :: ys).length + (i + 1) = (y :: ys).length + (1 + i) := by omega
          rw [h1, Nat.add_mod_left]
    | cons y ys =>
      have hk_lt : k < xs.length := by
        by_contra hge
        have : xs.drop k = [] := List.drop_eq_nil_of_le (by omega)
        rw [this] at hcur; cases hcur
      have hy : y = xs[k] := by
        have hd := List.drop_eq_getElem_cons hk_lt
        rw [hd] at hcur; exact (List.cons.inj hcur).1
      have hys : ys = xs.drop (k + 1) := by
        have hd := List.drop_eq_getElem_cons hk_lt
        rw [hd] at hcur; exact (List.cons.inj hcur).2
      unfold repeatToLenGo
      cases i with
      | zero =>
        simp only [List.getD_cons_zero, Nat.add_zero, Nat.mod_eq_of_lt hk_lt,
          getD_eq_getElem_int hk_lt, hy]
      | succ i =>
        simp only [List.getD_cons_succ]
        have hrec := repeatToLenGo_getD hne rem (k + 1) ys hys (by omega) i (by omega)
        rw [hrec]
        rw [show k + 1 + i = k + (i + 1) by omega]

theorem getD_repeatToLen {xs : List Int} (hne : xs ≠ []) (L : Nat) {i : Nat} (hi : i < L) :
    (repeatToLen L xs).getD i 0 = xs.getD (i % xs.length) 0 := by
  unfold repeatToLen
  have h := repeatToLenGo_getD hne L 0 xs rfl (Nat.zero_le _) i hi
  simpa using h

/-- Chunk a list into `m` consecutive blocks of length `K`. -/
def takeBlocks (K : Nat) : Nat → List Int → List (List Int)
  | 0, _ => []
  | m + 1, xs => xs.take K :: takeBlocks K m (xs.drop K)

lemma takeBlocks_length (K m : Nat) (xs : List Int) : (takeBlocks K m xs).length = m := by
  induction m generalizing xs with
  | zero => rfl
  | succ m ih => simp [takeBlocks, ih]

lemma getD_takeBlocks (K : Nat) :
    ∀ (m : Nat) (xs : List Int) (j r : Nat), j < m → r < K → j * K + r < xs.length →
      ((takeBlocks K m xs).getD j []).getD r 0 = xs.getD (j * K + r) 0
  | 0, _, _, _, hj, _, _ => by omega
  | m + 1, xs, 0, r, _, hr, hlt => by
    simp only [takeBlocks, List.getD_cons_zero, Nat.zero_mul, Nat.zero_add]
    have h1 : r < (xs.take K).length := by rw [List.length_take]; omega
    rw [getD_eq_getElem_int h1, List.getElem_take, ← getD_eq_getElem_int (by omega)]
  | m + 1, xs, j + 1, r, hj, hr, hlt => by
    simp only [takeBlocks, List.getD_cons_succ]
    have hlt' : j * K + r < (xs.drop K).length := by
      rw [List.length_drop]
      have hmul : (j + 1) * K = j * K + K := by ring
      omega
    rw [getD_takeBlocks K m (xs.drop K) j r (by omega) hr hlt']
    have h1 : j * K + r < (xs.drop K).length := hlt'
    rw [getD_eq_getElem_int h1, List.getElem_drop, getD_eq_getElem_int hlt]
    congr 1; ring

/-- One forward-difference pass over a list of blocks: `[B0, B1, ...] ↦ [B1 - B0, ...]`. -/
def blockDiffStep : List (List Int) → List (List Int)
  | [] => []
  | [_] => []
  | b0 :: b1 :: rest => subList b1 b0 :: blockDiffStep (b1 :: rest)

lemma blockDiffStep_length : ∀ (bs : List (List Int)),
    (blockDiffStep bs).length = bs.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b1 :: rest => by
    simp only [blockDiffStep, List.length_cons]
    have ih := blockDiffStep_length (b1 :: rest)
    simp only [List.length_cons] at ih
    omega

lemma getD_blockDiffStep : ∀ (bs : List (List Int)) (j r : Nat),
    j + 1 < bs.length →
    ((blockDiffStep bs).getD j []).getD r 0 =
      (bs.getD (j + 1) []).getD r 0 - (bs.getD j []).getD r 0
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | b0 :: b1 :: rest, 0, r, _ => by
    simp only [blockDiffStep, List.getD_cons_zero, List.getD_cons_succ]
    exact congrFun (polyFPS_subList b1 b0) r
  | b0 :: b1 :: rest, j + 1, r, h => by
    simp only [blockDiffStep, List.getD_cons_succ]
    exact getD_blockDiffStep (b1 :: rest) j r (by simp at h ⊢; omega)

/-- Minimum element of a nonempty `List Int`. -/
def listMin : List Int → Int
  | [] => 0
  | x :: xs => xs.foldl min x

lemma listMin_le_mem {xs : List Int} {x : Int} (hx : x ∈ xs) : listMin xs ≤ x := by
  cases xs with
  | nil => simp at hx
  | cons a tl =>
    unfold listMin
    have hfold : ∀ (ys : List Int) (m : Int), ys.foldl min m ≤ m ∧ ∀ y ∈ ys, ys.foldl min m ≤ y := by
      intro ys; induction ys with
      | nil => intro m; exact ⟨le_refl m, fun _ h => by simp at h⟩
      | cons z zs ih =>
        intro m
        rcases ih (min m z) with ⟨h1, h2⟩
        refine ⟨le_trans h1 (min_le_left m z), fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact le_trans h1 (min_le_right m y)
        · exact h2 y hy'
    rcases hfold tl a with ⟨h1, h2⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h1
    · exact h2 x hx'

lemma listMin_le_getD {xs : List Int} (hne : xs ≠ []) {i : Nat} (hi : i < xs.length) :
    listMin xs ≤ xs.getD i 0 := by
  rw [getD_eq_getElem_int hi]
  exact listMin_le_mem (List.getElem_mem hi)

/-- Linear scan for the first window `[W, W + a)` with `W ≥ Z` where every entry is `≥ thresh`. -/
def findWindowGo (a : Nat) (thresh : Int) : Nat → Nat → List Int → Option Nat
  | _, _, [] => none
  | idx, streak, x :: xs =>
    if thresh ≤ x then
      let streak' := streak + 1
      if a ≤ streak' then some (idx + 1 - a)
      else findWindowGo a thresh (idx + 1) streak' xs
    else findWindowGo a thresh (idx + 1) 0 xs

def findWindow (xs : List Int) (a Z : Nat) (thresh : Int) : Option Nat :=
  if a = 0 then some Z
  else findWindowGo a thresh Z 0 (xs.drop Z)

private lemma findWindowGo_spec (a : Nat) (ha : 1 ≤ a) (thresh : Int) (xs0 : List Int) :
    ∀ (idx streak : Nat) (xs : List Int) (W : Nat),
      xs = xs0.drop idx → idx ≤ xs0.length → streak ≤ idx →
      (∀ t, idx - streak ≤ t → t < idx → thresh ≤ xs0.getD t 0) →
      findWindowGo a thresh idx streak xs = some W →
      idx - streak ≤ W ∧ W + a ≤ xs0.length ∧ ∀ t, W ≤ t → t < W + a → thresh ≤ xs0.getD t 0
  | _, _, [], _, _, _, _, _, h => by simp [findWindowGo] at h
  | idx, streak, x :: xs, W, hxs, hidx, hst, hprev, h => by
    have hidx_lt : idx < xs0.length := by
      by_contra hge
      have : xs0.drop idx = [] := List.drop_eq_nil_of_le (by omega)
      rw [this] at hxs; cases hxs
    have hx_eq : x = xs0.getD idx 0 := by
      have hd := List.drop_eq_getElem_cons hidx_lt
      rw [hd] at hxs
      rw [getD_eq_getElem_int hidx_lt, (List.cons.inj hxs).1]
    have hxs_eq : xs = xs0.drop (idx + 1) := by
      have hd := List.drop_eq_getElem_cons hidx_lt
      rw [hd] at hxs; exact (List.cons.inj hxs).2
    unfold findWindowGo at h
    by_cases h1 : thresh ≤ x
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : a ≤ streak + 1
      · simp only [h2, ↓reduceIte] at h
        injection h with hW
        subst hW
        refine ⟨by omega, by omega, fun t ht1 ht2 => ?_⟩
        by_cases hti : t = idx
        · subst hti; rw [← hx_eq]; exact h1
        · exact hprev t (by omega) (by omega)
      · simp only [h2, ↓reduceIte] at h
        have hrec := findWindowGo_spec a ha thresh xs0 (idx + 1) (streak + 1) xs W
          hxs_eq (by omega) (by omega) (fun t ht1 ht2 => by
            by_cases hti : t = idx
            · subst hti; rw [← hx_eq]; exact h1
            · exact hprev t (by omega) (by omega)) h
        exact ⟨by omega, hrec.2.1, hrec.2.2⟩
    · simp only [h1, ↓reduceIte] at h
      have hrec := findWindowGo_spec a ha thresh xs0 (idx + 1) 0 xs W
        hxs_eq (by omega) (by omega) (fun t ht1 ht2 => by omega) h
      exact ⟨by omega, hrec.2.1, hrec.2.2⟩

theorem findWindow_spec {xs : List Int} {a Z W : Nat} {thresh : Int}
    (ha : 1 ≤ a) (hZ : Z ≤ xs.length) (h : findWindow xs a Z thresh = some W) :
    Z ≤ W ∧ W + a ≤ xs.length ∧ ∀ t, W ≤ t → t < W + a → thresh ≤ xs.getD t 0 := by
  unfold findWindow at h
  have ha0 : a ≠ 0 := by omega
  simp only [ha0, ↓reduceIte] at h
  have hres := findWindowGo_spec a ha thresh xs Z 0 (xs.drop Z) W rfl hZ (Nat.zero_le _)
    (fun _ h1 h2 => by omega) h
  simpa using hres

/-- Smallest `Z` such that `xs[i] ≥ 0` for all `i ∈ [Z, xs.length)`. -/
def lastNegPlusOneGo : Nat → Nat → List Int → Nat
  | _, best, [] => best
  | idx, best, x :: xs =>
    lastNegPlusOneGo (idx + 1) (if x < 0 then idx + 1 else best) xs

def lastNegPlusOne (xs : List Int) : Nat := lastNegPlusOneGo 0 0 xs

private lemma lastNegPlusOneGo_spec (xs0 : List Int) :
    ∀ (idx best : Nat) (xs : List Int),
      xs = xs0.drop idx → idx ≤ xs0.length → best ≤ idx →
      (∀ t, best ≤ t → t < idx → 0 ≤ xs0.getD t 0) →
      lastNegPlusOneGo idx best xs ≤ xs0.length ∧
        ∀ t, lastNegPlusOneGo idx best xs ≤ t → t < xs0.length → 0 ≤ xs0.getD t 0
  | idx, best, [], hxs, hidx, hbest, hprev => by
    have hEq : idx = xs0.length := by
      have := congrArg List.length hxs; simp at this; omega
    subst hEq
    exact ⟨hbest, hprev⟩
  | idx, best, x :: xs, hxs, hidx, hbest, hprev => by
    have hidx_lt : idx < xs0.length := by
      by_contra hge
      have : xs0.drop idx = [] := List.drop_eq_nil_of_le (by omega)
      rw [this] at hxs; cases hxs
    have hx_eq : x = xs0.getD idx 0 := by
      have hd := List.drop_eq_getElem_cons hidx_lt
      rw [hd] at hxs
      rw [getD_eq_getElem_int hidx_lt, (List.cons.inj hxs).1]
    have hxs_eq : xs = xs0.drop (idx + 1) := by
      have hd := List.drop_eq_getElem_cons hidx_lt
      rw [hd] at hxs; exact (List.cons.inj hxs).2
    unfold lastNegPlusOneGo
    split_ifs with hneg
    · exact lastNegPlusOneGo_spec xs0 (idx + 1) (idx + 1) xs hxs_eq (by omega) (by omega)
        (fun _ h1 h2 => by omega)
    · exact lastNegPlusOneGo_spec xs0 (idx + 1) best xs hxs_eq (by omega) (by omega)
        (fun t h1 h2 => by
          by_cases hti : t = idx
          · subst hti; rw [← hx_eq]; omega
          · exact hprev t h1 (by omega))

theorem lastNegPlusOne_spec (xs : List Int) :
    lastNegPlusOne xs ≤ xs.length ∧
      ∀ t, lastNegPlusOne xs ≤ t → t < xs.length → 0 ≤ xs.getD t 0 :=
  lastNegPlusOneGo_spec xs 0 0 xs rfl (Nat.zero_le _) (Nat.zero_le _) (fun _ h1 h2 => by omega)

end OddPartHooksQuZangConjectureFails.ListOps
