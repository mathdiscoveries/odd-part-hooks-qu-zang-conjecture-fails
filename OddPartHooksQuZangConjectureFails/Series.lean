/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.Core
public import Mathlib.Data.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Formal power series and marked-cell generating function for `OddPartHooksQuZangConjectureFails`

Proves the Craig–Dawsey–Han / Qu–Zang marked-row generating function identity
in pure `FPS := Nat → Int` form (called Eq. (7.1) in this file):

  `B_H = oddPartsFPS * ∑_{A=0}^{H-1} ∑_{r=0}^{⌊A/2⌋} (-1)^r div1Minus (2*(h+1+r)) (...)`

along with the exact Pascal and ratio recurrences for `boxFPS h d` (the Gaussian
binomial `[h + d choose d]_x`) and the odd-part factorization of `oddPartsFPS`.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.Series

open OddPartHooksQuZangConjectureFails
open OddPartHooksQuZangConjectureFails.Core

/-! ## Section 1: Formal power series `FPS := Nat → Int` -/

abbrev FPS := Nat → Int

def zeroFPS : FPS := fun _ => 0
def oneFPS : FPS := fun n => if n = 0 then 1 else 0
def addFPS (f g : FPS) : FPS := fun n => f n + g n
def subFPS (f g : FPS) : FPS := fun n => f n - g n
def negFPS (f : FPS) : FPS := fun n => -f n
def scaleFPS (c : Int) (f : FPS) : FPS := fun n => c * f n
def shiftFPS (s : Nat) (f : FPS) : FPS := fun n => if s ≤ n then f (n - s) else 0
def mulFPS (f g : FPS) : FPS := fun n => ∑ i ∈ Finset.range (n + 1), f i * g (n - i)
def geomFPS (a : Nat) : FPS := fun n => if 1 ≤ a ∧ a ∣ n then 1 else 0
def mul1Minus (a : Nat) (f : FPS) : FPS := fun n => f n - if a ≤ n then f (n - a) else 0
def div1Minus (a : Nat) (f : FPS) : FPS := mulFPS (geomFPS a) f
def polyFPS (p : List Int) : FPS := fun n => p.getD n 0
def subQ2 (f : FPS) : FPS := fun n => if n % 2 = 0 then f (n / 2) else 0

lemma sum_range_eq_list_sum {α : Type*} [AddCommMonoid α] (f : Nat → α) (n : Nat) :
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, ih]

lemma list_sum_map_const {α : Type*} (L : List α) (c : Nat) :
    (L.map (fun _ => c)).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons _ tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, ih]; omega

lemma list_sum_replicate_nat (k a : Nat) : (List.replicate k a).sum = k * a := by
  induction k with
  | zero => simp
  | succ k ih => simp only [List.replicate_succ, List.sum_cons, Nat.succ_mul, ih]; omega

lemma mulFPS_comm (f g : FPS) : mulFPS f g = mulFPS g f := by
  funext n
  unfold mulFPS
  refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
  · intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 : i₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁)
    have h2 : i₂ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₂)
    omega
  · intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show n - (n - i) = i by omega, mul_comm]

lemma mulFPS_one_left (f : FPS) : mulFPS oneFPS f = f := by
  funext n
  unfold mulFPS oneFPS
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

lemma mulFPS_one_right (f : FPS) : mulFPS f oneFPS = f := by
  rw [mulFPS_comm, mulFPS_one_left]

lemma mulFPS_zero_left (f : FPS) : mulFPS zeroFPS f = zeroFPS := by
  funext n; simp [mulFPS, zeroFPS]

lemma mulFPS_zero_right (f : FPS) : mulFPS f zeroFPS = zeroFPS := by
  rw [mulFPS_comm, mulFPS_zero_left]

lemma mulFPS_add_left (f g h : FPS) : mulFPS (addFPS f g) h = addFPS (mulFPS f h) (mulFPS g h) := by
  funext n
  simp only [mulFPS, addFPS, add_mul, Finset.sum_add_distrib]

lemma mulFPS_add_right (f g h : FPS) : mulFPS f (addFPS g h) = addFPS (mulFPS f g) (mulFPS f h) := by
  rw [mulFPS_comm, mulFPS_add_left, mulFPS_comm g f, mulFPS_comm h f]

lemma mulFPS_sub_left (f g h : FPS) : mulFPS (subFPS f g) h = subFPS (mulFPS f h) (mulFPS g h) := by
  funext n
  simp only [mulFPS, subFPS, sub_mul, Finset.sum_sub_distrib]

lemma mulFPS_sub_right (f g h : FPS) : mulFPS f (subFPS g h) = subFPS (mulFPS f g) (mulFPS f h) := by
  rw [mulFPS_comm, mulFPS_sub_left, mulFPS_comm g f, mulFPS_comm h f]

lemma mulFPS_scale_left (c : Int) (f g : FPS) :
    mulFPS (scaleFPS c f) g = scaleFPS c (mulFPS f g) := by
  funext n
  simp only [mulFPS, scaleFPS, mul_assoc, Finset.mul_sum]

lemma mulFPS_scale_right (c : Int) (f g : FPS) :
    mulFPS f (scaleFPS c g) = scaleFPS c (mulFPS f g) := by
  rw [mulFPS_comm, mulFPS_scale_left, mulFPS_comm]

lemma mulFPS_assoc (f g h : FPS) : mulFPS (mulFPS f g) h = mulFPS f (mulFPS g h) := by
  funext n
  unfold mulFPS
  simp only [Finset.sum_mul, Finset.mul_sum]
  have hL :
      ∑ x ∈ Finset.range (n + 1), ∑ y ∈ Finset.range (x + 1), f y * g (x - y) * h (n - x) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n),
        f p.1 * (g p.2 * h (n - (p.1 + p.2))) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      simp only [Prod.mk.injEq] at heq
      exact Sigma.ext (by omega) (heq_of_eq (by omega))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      rcases q with ⟨q1, q2⟩
      refine ⟨⟨q1 + q2, q1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · dsimp only; exact Prod.ext rfl (by omega)
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have hsub : p.2 + (p.1 - p.2) = p.1 := by omega
      rw [hsub, mul_assoc]
  have hR :
      ∑ x ∈ Finset.range (n + 1), ∑ y ∈ Finset.range (n - x + 1), f x * (g y * h (n - x - y)) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 + p.2 ≤ n),
        f p.1 * (g p.2 * h (n - (p.1 + p.2))) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Sigma.ext heq.1 (heq_of_eq heq.2)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      exact ⟨⟨q.1, q.2⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
    · intro p _
      rw [Nat.sub_sub]
  rw [hL, hR]

lemma mulFPS_shift_left (s : Nat) (f g : FPS) :
    mulFPS (shiftFPS s f) g = shiftFPS s (mulFPS f g) := by
  funext n
  unfold mulFPS shiftFPS
  by_cases hsn : s ≤ n
  · simp only [hsn, ↓reduceIte]
    have h1 : ∑ i ∈ Finset.range (n + 1), (if s ≤ i then f (i - s) else 0) * g (n - i) =
        ∑ i ∈ (Finset.range (n + 1)).filter (fun i => s ≤ i), f (i - s) * g (n - i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [h1]
    refine Finset.sum_bij (fun i _ => i - s) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨j + s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      congr 2; omega
  · simp only [hsn, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hns : ¬ s ≤ i := by omega
    simp [hns]

lemma mulFPS_shift_right (s : Nat) (f g : FPS) :
    mulFPS f (shiftFPS s g) = shiftFPS s (mulFPS f g) := by
  rw [mulFPS_comm, mulFPS_shift_left, mulFPS_comm]

lemma shiftFPS_zero (f : FPS) : shiftFPS 0 f = f := by
  funext n; simp [shiftFPS]

lemma shiftFPS_shiftFPS (s t : Nat) (f : FPS) :
    shiftFPS s (shiftFPS t f) = shiftFPS (s + t) f := by
  funext n; unfold shiftFPS
  split_ifs with h1 h2 h3
  · congr 1; omega
  · omega
  · omega
  · rfl
  · omega
  · rfl

lemma shiftFPS_add (s : Nat) (f g : FPS) :
    shiftFPS s (addFPS f g) = addFPS (shiftFPS s f) (shiftFPS s g) := by
  funext n; unfold shiftFPS addFPS; by_cases h : s ≤ n <;> simp [h]

lemma shiftFPS_scale (s : Nat) (c : Int) (f : FPS) :
    shiftFPS s (scaleFPS c f) = scaleFPS c (shiftFPS s f) := by
  funext n; unfold shiftFPS scaleFPS; by_cases h : s ≤ n <;> simp [h]

lemma mul1Minus_eq_mulFPS (a : Nat) (f : FPS) :
    mul1Minus a f = mulFPS (subFPS oneFPS (shiftFPS a oneFPS)) f := by
  rw [mulFPS_sub_left, mulFPS_one_left, mulFPS_shift_left, mulFPS_one_left]
  rfl

lemma mul1Minus_comm (a b : Nat) (f : FPS) :
    mul1Minus a (mul1Minus b f) = mul1Minus b (mul1Minus a f) := by
  rw [mul1Minus_eq_mulFPS a, mul1Minus_eq_mulFPS b, mul1Minus_eq_mulFPS b, mul1Minus_eq_mulFPS a]
  rw [← mulFPS_assoc, ← mulFPS_assoc, mulFPS_comm (subFPS oneFPS (shiftFPS a oneFPS))]

lemma mul1Minus_mulFPS_left (a : Nat) (f g : FPS) :
    mul1Minus a (mulFPS f g) = mulFPS (mul1Minus a f) g := by
  rw [mul1Minus_eq_mulFPS, mul1Minus_eq_mulFPS, mulFPS_assoc]

lemma mul1Minus_mulFPS_right (a : Nat) (f g : FPS) :
    mul1Minus a (mulFPS f g) = mulFPS f (mul1Minus a g) := by
  rw [mulFPS_comm, mul1Minus_mulFPS_left, mulFPS_comm]

lemma mul1Minus_add (a : Nat) (f g : FPS) :
    mul1Minus a (addFPS f g) = addFPS (mul1Minus a f) (mul1Minus a g) := by
  rw [mul1Minus_eq_mulFPS, mulFPS_add_right, ← mul1Minus_eq_mulFPS, ← mul1Minus_eq_mulFPS]

lemma mul1Minus_sub (a : Nat) (f g : FPS) :
    mul1Minus a (subFPS f g) = subFPS (mul1Minus a f) (mul1Minus a g) := by
  rw [mul1Minus_eq_mulFPS, mulFPS_sub_right, ← mul1Minus_eq_mulFPS, ← mul1Minus_eq_mulFPS]

lemma mul1Minus_scale (a : Nat) (c : Int) (f : FPS) :
    mul1Minus a (scaleFPS c f) = scaleFPS c (mul1Minus a f) := by
  rw [mul1Minus_eq_mulFPS, mulFPS_scale_right, ← mul1Minus_eq_mulFPS]

lemma mul1Minus_shift (a s : Nat) (f : FPS) :
    mul1Minus a (shiftFPS s f) = shiftFPS s (mul1Minus a f) := by
  rw [mul1Minus_eq_mulFPS, mulFPS_shift_right, ← mul1Minus_eq_mulFPS]

lemma mul1Minus_geomFPS {a : Nat} (ha : 1 ≤ a) :
    mul1Minus a (geomFPS a) = oneFPS := by
  funext n
  unfold mul1Minus geomFPS oneFPS
  by_cases hn0 : n = 0
  · subst hn0
    have hna : ¬ a ≤ 0 := by omega
    simp [ha, hna]
  · simp only [hn0, ↓reduceIte]
    by_cases han : a ≤ n
    · simp only [han, ↓reduceIte]
      have hdvd : a ∣ n ↔ a ∣ (n - a) := by
        constructor
        · rintro ⟨q, hq⟩
          exact ⟨q - 1, by cases q with | zero => omega | succ q => simp [Nat.mul_succ] at hq ⊢; omega⟩
        · rintro ⟨q, hq⟩
          exact ⟨q + 1, by rw [Nat.mul_succ]; omega⟩
      by_cases hd : a ∣ n
      · simp [ha, hd, hdvd.mp hd]
      · simp [ha, hd, show ¬ a ∣ (n - a) from fun h => hd (hdvd.mpr h)]
    · simp only [han, ↓reduceIte, sub_zero]
      have hnd : ¬ a ∣ n := fun ⟨q, hq⟩ => by
        cases q with
        | zero => omega
        | succ q => simp [Nat.mul_succ] at hq; omega
      simp [hnd]

lemma mul1Minus_div1Minus {a : Nat} (ha : 1 ≤ a) (f : FPS) :
    mul1Minus a (div1Minus a f) = f := by
  unfold div1Minus
  rw [mul1Minus_mulFPS_left, mul1Minus_geomFPS ha, mulFPS_one_left]

lemma div1Minus_mul1Minus {a : Nat} (ha : 1 ≤ a) (f : FPS) :
    div1Minus a (mul1Minus a f) = f := by
  unfold div1Minus
  rw [mul1Minus_eq_mulFPS, ← mulFPS_assoc, mulFPS_comm (geomFPS a),
    ← mul1Minus_eq_mulFPS, mul1Minus_geomFPS ha, mulFPS_one_left]

lemma div1Minus_eq_rec {a : Nat} (ha : 1 ≤ a) (f : FPS) (n : Nat) :
    div1Minus a f n = f n + if a ≤ n then div1Minus a f (n - a) else 0 := by
  have h := congrFun (mul1Minus_div1Minus ha f) n
  unfold mul1Minus at h
  linarith

lemma div1Minus_comm (a b : Nat) (f : FPS) :
    div1Minus a (div1Minus b f) = div1Minus b (div1Minus a f) := by
  unfold div1Minus
  rw [← mulFPS_assoc, ← mulFPS_assoc, mulFPS_comm (geomFPS a)]

lemma div1Minus_mulFPS_left (a : Nat) (f g : FPS) :
    div1Minus a (mulFPS f g) = mulFPS (div1Minus a f) g := by
  unfold div1Minus; rw [mulFPS_assoc]

lemma div1Minus_mulFPS_right (a : Nat) (f g : FPS) :
    div1Minus a (mulFPS f g) = mulFPS f (div1Minus a g) := by
  rw [mulFPS_comm, div1Minus_mulFPS_left, mulFPS_comm]

lemma div1Minus_add (a : Nat) (f g : FPS) :
    div1Minus a (addFPS f g) = addFPS (div1Minus a f) (div1Minus a g) := by
  unfold div1Minus; rw [mulFPS_add_right]

lemma div1Minus_sub (a : Nat) (f g : FPS) :
    div1Minus a (subFPS f g) = subFPS (div1Minus a f) (div1Minus a g) := by
  unfold div1Minus; rw [mulFPS_sub_right]

lemma div1Minus_scale (a : Nat) (c : Int) (f : FPS) :
    div1Minus a (scaleFPS c f) = scaleFPS c (div1Minus a f) := by
  unfold div1Minus; rw [mulFPS_scale_right]

lemma div1Minus_shift (a s : Nat) (f : FPS) :
    div1Minus a (shiftFPS s f) = shiftFPS s (div1Minus a f) := by
  unfold div1Minus; rw [mulFPS_shift_right]

lemma subQ2_one : subQ2 oneFPS = oneFPS := by
  funext n; unfold subQ2 oneFPS; split_ifs <;> omega

lemma subQ2_add (f g : FPS) : subQ2 (addFPS f g) = addFPS (subQ2 f) (subQ2 g) := by
  funext n; unfold subQ2 addFPS; by_cases h : n % 2 = 0 <;> simp [h]

lemma subQ2_shift (s : Nat) (f : FPS) : subQ2 (shiftFPS s f) = shiftFPS (2 * s) (subQ2 f) := by
  funext n; unfold subQ2 shiftFPS
  by_cases hn : n % 2 = 0
  · by_cases hle : s ≤ n / 2
    · have h2s : 2 * s ≤ n := by omega
      have hpar : (n - 2 * s) % 2 = 0 := by omega
      have hdiv : (n - 2 * s) / 2 = n / 2 - s := by omega
      simp [hn, hle, h2s, hpar, hdiv]
    · have h2s : ¬ 2 * s ≤ n := by omega
      simp [hn, hle, h2s]
  · by_cases h2s : 2 * s ≤ n
    · have hpar : ¬ (n - 2 * s) % 2 = 0 := by omega
      simp [hn, h2s, hpar]
    · simp [hn, h2s]

lemma subQ2_mulFPS (f g : FPS) : subQ2 (mulFPS f g) = mulFPS (subQ2 f) (subQ2 g) := by
  funext n
  unfold subQ2 mulFPS
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte]
    have h1 : ∑ i ∈ Finset.range (n + 1), (if i % 2 = 0 then f (i / 2) else 0) *
        (if (n - i) % 2 = 0 then g ((n - i) / 2) else 0) =
        ∑ i ∈ (Finset.range (n + 1)).filter (fun i => i % 2 = 0),
          f (i / 2) * g ((n - i) / 2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hip : i % 2 = 0
      · have hnp : (n - i) % 2 = 0 := by omega
        simp [hip, hnp]
      · simp [hip]
    rw [h1]
    refine Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    · intro j₁ _ j₂ _ h; omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨i / 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      congr 2 <;> omega
  · simp only [hn, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hip : i % 2 = 0
    · have hnp : ¬ (n - i) % 2 = 0 := by omega
      simp [hip, hnp]
    · simp [hip]

lemma subQ2_mul1Minus (a : Nat) (f : FPS) :
    subQ2 (mul1Minus a f) = mul1Minus (2 * a) (subQ2 f) := by
  funext n; unfold subQ2 mul1Minus
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte]
    by_cases han : a ≤ n / 2
    · have h2a : 2 * a ≤ n := by omega
      have hpar : (n - 2 * a) % 2 = 0 := by omega
      simp only [han, h2a, hpar, ↓reduceIte]
      congr 2; omega
    · have h2a : ¬ 2 * a ≤ n := by omega
      simp [han, h2a]
  · simp only [hn, ↓reduceIte]
    by_cases h2a : 2 * a ≤ n
    · have hpar : ¬ (n - 2 * a) % 2 = 0 := by omega
      simp [h2a, hpar]
    · simp [h2a]

lemma mulFPS_finset_sum_left {ι : Type*} (s : Finset ι) (F : ι → FPS) (g : FPS) :
    mulFPS (fun n => ∑ x ∈ s, F x n) g = fun n => ∑ x ∈ s, mulFPS (F x) g n := by
  funext n
  unfold mulFPS
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

lemma mulFPS_finset_sum_right {ι : Type*} (s : Finset ι) (f : FPS) (G : ι → FPS) :
    mulFPS f (fun n => ∑ x ∈ s, G x n) = fun n => ∑ x ∈ s, mulFPS f (G x) n := by
  funext n
  rw [mulFPS_comm]
  have h := congrFun (mulFPS_finset_sum_left s G f) n
  simpa [mulFPS_comm] using h

/-! ## Section 2: Filtered partitions and multiplicative factorization -/

/-- General partition generator for any boolean predicate `P` on positive parts. -/
def partsList (P : Nat → Bool) : Nat → Nat → Nat → List (List Nat)
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | f + 1, n + 1, m =>
    ((List.range' 1 (min (n + 1) m)).filter P).flatMap
      (fun a => (partsList P f (n + 1 - a) a).map (a :: ·))

def partFPS (P : Nat → Bool) : FPS := fun n => ((partsList P n n n).length : Int)

def isOddB (a : Nat) : Bool := a % 2 == 1

lemma partsList_isOddB : partsList isOddB = gen := by
  funext f n m
  induction f generalizing n m with
  | zero => cases n <;> rfl
  | succ f ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [partsList, gen, ih]
      rfl

def oddPartsFPS : FPS := partFPS isOddB

lemma oddPartsFPS_eq (n : Nat) : oddPartsFPS n = ((oddParts n).length : Int) := by
  unfold oddPartsFPS partFPS oddParts
  rw [partsList_isOddB]

lemma mem_partsList {P : Nat → Bool} {f n m : Nat} (hf : n ≤ f) {l : List Nat} :
    l ∈ partsList P f n m ↔
      l.Pairwise (· ≥ ·) ∧ (∀ a ∈ l, 1 ≤ a ∧ P a = true ∧ a ≤ m) ∧ l.sum = n := by
  induction f generalizing n m l with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    simp only [partsList, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨_, hall, hsum⟩
      cases l with
      | nil => rfl
      | cons a tl =>
        have ha := (hall a (by simp)).1
        simp only [List.sum_cons] at hsum; omega
  | succ f ih =>
    cases n with
    | zero =>
      simp only [partsList, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨_, hall, hsum⟩
        cases l with
        | nil => rfl
        | cons a tl =>
          have ha := (hall a (by simp)).1
          simp only [List.sum_cons] at hsum; omega
    | succ n =>
      simp only [partsList, List.mem_flatMap, List.mem_filter, List.mem_range'_1, List.mem_map]
      constructor
      · rintro ⟨a, ⟨⟨ha1, ha_lt⟩, hPa⟩, tl, htl, rfl⟩
        rcases (ih (n := n + 1 - a) (m := a) (by omega)).mp htl with ⟨hpw, hall, hsum⟩
        refine ⟨pairwise_ge_cons.mpr ⟨fun x hx => (hall x hx).2.2, hpw⟩, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨by omega, hPa, by omega⟩
          · exact ⟨(hall x hx').1, (hall x hx').2.1, Nat.le_trans (hall x hx').2.2 (by omega)⟩
        · simp only [List.sum_cons]; omega
      · rintro ⟨hpw, hall, hsum⟩
        cases l with
        | nil => simp at hsum
        | cons a tl =>
          rcases pairwise_ge_cons.mp hpw with ⟨hle, hpw'⟩
          have ha := hall a (by simp)
          simp only [List.sum_cons] at hsum
          refine ⟨a, ⟨⟨by omega, by omega⟩, ha.2.1⟩, tl, ?_, rfl⟩
          exact (ih (n := n + 1 - a) (m := a) (by omega)).mpr
            ⟨hpw', fun x hx => ⟨(hall x (List.mem_cons_of_mem a hx)).1,
              (hall x (List.mem_cons_of_mem a hx)).2.1, hle x hx⟩, by omega⟩

lemma nodup_partsList (P : Nat → Bool) (f n m : Nat) : (partsList P f n m).Nodup := by
  induction f generalizing n m with
  | zero => cases n <;> simp [partsList]
  | succ f ih =>
    cases n with
    | zero => simp [partsList]
    | succ n =>
      simp only [partsList]
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro a _; exact (ih (n + 1 - a) a).map (fun _ _ h => (List.cons.inj h).2)
      · refine ((List.nodup_range').filter _).imp ?_
        intro a b hab l h1 h2
        simp only [List.mem_map] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩
        rcases h2 with ⟨_, _, h3⟩
        exact hab (List.cons.inj h3).1.symm

lemma mem_partsList_top {P : Nat → Bool} {n : Nat} {l : List Nat} :
    l ∈ partsList P n n n ↔ l.Pairwise (· ≥ ·) ∧ (∀ a ∈ l, 1 ≤ a ∧ P a = true) ∧ l.sum = n := by
  rw [mem_partsList (Nat.le_refl n)]
  constructor
  · rintro ⟨hpw, hall, hsum⟩
    exact ⟨hpw, fun a ha => ⟨(hall a ha).1, (hall a ha).2.1⟩, hsum⟩
  · rintro ⟨hpw, hall, hsum⟩
    exact ⟨hpw, fun a ha => ⟨(hall a ha).1, (hall a ha).2, hsum ▸ sum_ge_mem ha⟩, hsum⟩

/-- Merge two nonincreasing lists into one nonincreasing list. -/
def mergeDesc : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if y ≤ x then x :: mergeDesc xs (y :: ys)
    else y :: mergeDesc (x :: xs) ys

lemma mergeDesc_sum (xs ys : List Nat) : (mergeDesc xs ys).sum = xs.sum + ys.sum := by
  fun_induction mergeDesc xs ys with
  | case1 ys => simp
  | case2 x xs => simp
  | case3 x xs y ys h ih => simp only [List.sum_cons, ih]; omega
  | case4 x xs y ys h ih => simp only [List.sum_cons, ih]; omega

lemma mem_mergeDesc {xs ys : List Nat} {a : Nat} :
    a ∈ mergeDesc xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  fun_induction mergeDesc xs ys with
  | case1 ys => simp
  | case2 x xs => simp
  | case3 x xs y ys h ih => simp only [List.mem_cons, ih]; tauto
  | case4 x xs y ys h ih => simp only [List.mem_cons, ih]; tauto

lemma pairwise_mergeDesc {xs ys : List Nat}
    (hx : xs.Pairwise (· ≥ ·)) (hy : ys.Pairwise (· ≥ ·)) :
    (mergeDesc xs ys).Pairwise (· ≥ ·) := by
  fun_induction mergeDesc xs ys with
  | case1 ys => exact hy
  | case2 x xs => exact hx
  | case3 x xs y ys h ih =>
    rcases pairwise_ge_cons.mp hx with ⟨hle_x, hpw_xs⟩
    rcases pairwise_ge_cons.mp hy with ⟨hle_y, _⟩
    refine pairwise_ge_cons.mpr ⟨?_, ih hpw_xs hy⟩
    intro z hz
    rcases mem_mergeDesc.mp hz with hz' | hz'
    · exact hle_x z hz'
    · rcases List.mem_cons.mp hz' with rfl | hz''
      · exact h
      · exact Nat.le_trans (hle_y z hz'') h
  | case4 x xs y ys h ih =>
    rcases pairwise_ge_cons.mp hx with ⟨hle_x, _⟩
    rcases pairwise_ge_cons.mp hy with ⟨hle_y, hpw_ys⟩
    refine pairwise_ge_cons.mpr ⟨?_, ih hx hpw_ys⟩
    intro z hz
    rcases mem_mergeDesc.mp hz with hz' | hz'
    · rcases List.mem_cons.mp hz' with rfl | hz''
      · omega
      · have := hle_x z hz''; omega
    · exact hle_y z hz'

lemma filter_mergeDesc_left {P : Nat → Bool} {xs ys : List Nat}
    (hx : ∀ a ∈ xs, P a = true) (hy : ∀ a ∈ ys, P a = false) :
    (mergeDesc xs ys).filter P = xs := by
  fun_induction mergeDesc xs ys with
  | case1 ys => exact List.filter_eq_nil_iff.mpr (fun a ha => by rw [hy a ha]; decide)
  | case2 x xs => exact List.filter_eq_self.mpr hx
  | case3 x xs y ys h ih =>
    rw [List.filter_cons, hx x (by simp), if_pos rfl]
    congr 1
    exact ih (fun a ha => hx a (List.mem_cons_of_mem x ha)) hy
  | case4 x xs y ys h ih =>
    rw [List.filter_cons, hy y (by simp), if_neg Bool.false_ne_true]
    exact ih hx (fun a ha => hy a (List.mem_cons_of_mem y ha))

lemma filter_mergeDesc_right {P : Nat → Bool} {xs ys : List Nat}
    (hx : ∀ a ∈ xs, P a = false) (hy : ∀ a ∈ ys, P a = true) :
    (mergeDesc xs ys).filter P = ys := by
  fun_induction mergeDesc xs ys with
  | case1 ys => exact List.filter_eq_self.mpr hy
  | case2 x xs => exact List.filter_eq_nil_iff.mpr (fun a ha => by rw [hx a ha]; decide)
  | case3 x xs y ys h ih =>
    rw [List.filter_cons, hx x (by simp), if_neg Bool.false_ne_true]
    exact ih (fun a ha => hx a (List.mem_cons_of_mem x ha)) hy
  | case4 x xs y ys h ih =>
    rw [List.filter_cons, hy y (by simp), if_pos rfl]
    congr 1
    exact ih hx (fun a ha => hy a (List.mem_cons_of_mem y ha))

lemma mergeDesc_nil_right (xs : List Nat) : mergeDesc xs [] = xs := by
  cases xs <;> simp [mergeDesc]

lemma mergeDesc_filter {P₁ P₂ : Nat → Bool} {l : List Nat}
    (hpw : l.Pairwise (· ≥ ·))
    (hpart : ∀ a ∈ l, (P₁ a = true ∧ P₂ a = false) ∨ (P₁ a = false ∧ P₂ a = true)) :
    mergeDesc (l.filter P₁) (l.filter P₂) = l := by
  induction l with
  | nil => simp [mergeDesc]
  | cons a tl ih =>
    rcases pairwise_ge_cons.mp hpw with ⟨hle, hpw'⟩
    have htl := ih hpw' (fun b hb => hpart b (List.mem_cons_of_mem a hb))
    rcases hpart a (by simp) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [List.filter_cons, h1, h2, ↓reduceIte, Bool.false_eq_true]
      cases hf2 : tl.filter P₂ with
      | nil =>
        rw [hf2, mergeDesc_nil_right] at htl
        rw [mergeDesc_nil_right, htl]
      | cons y ys =>
        have hy_mem : y ∈ tl := (List.mem_filter.mp (hf2 ▸ List.mem_cons_self ..)).1
        have hya : y ≤ a := hle y hy_mem
        unfold mergeDesc
        simp only [hya, ↓reduceIte]
        congr 1
        rw [← hf2]
        exact htl
    · simp only [List.filter_cons, h1, h2, ↓reduceIte, Bool.false_eq_true]
      cases hf1 : tl.filter P₁ with
      | nil =>
        rw [hf1] at htl
        simp only [mergeDesc] at htl ⊢
        exact congrArg (a :: ·) htl
      | cons x xs =>
        have hx_mem : x ∈ tl := (List.mem_filter.mp (hf1 ▸ List.mem_cons_self ..)).1
        have hxa : x ≤ a := hle x hx_mem
        have hxne : x ≠ a := by
          intro heq
          have hx1 : P₁ x = true := (List.mem_filter.mp (hf1 ▸ List.mem_cons_self ..)).2
          rw [heq, h1] at hx1
          exact Bool.false_ne_true hx1
        have hnot : ¬ a ≤ x := by omega
        unfold mergeDesc
        simp only [hnot, ↓reduceIte]
        congr 1
        rw [← hf1]
        exact htl

/-- **Multiplicative partition theorem**: disjoint part sets multiply generating functions. -/
theorem partFPS_or_disjoint {P₁ P₂ : Nat → Bool}
    (hdisj : ∀ a, !(P₁ a && P₂ a) = true) :
    partFPS (fun a => P₁ a || P₂ a) = mulFPS (partFPS P₁) (partFPS P₂) := by
  funext n
  unfold partFPS mulFPS
  dsimp only
  norm_cast
  -- Build a nodup list of pairs (l₁, l₂) with sum = n
  let pairs : List (List Nat × List Nat) :=
    (List.range (n + 1)).flatMap fun i =>
      (partsList P₁ i i i).flatMap fun l₁ =>
        (partsList P₂ (n - i) (n - i) (n - i)).map fun l₂ => (l₁, l₂)
  have hpairs_len : pairs.length =
      ∑ i ∈ Finset.range (n + 1), (partsList P₁ i i i).length * (partsList P₂ (n - i) (n - i) (n - i)).length := by
    unfold pairs
    rw [List.length_flatMap]
    have hsum : ∀ L : List Nat, (L.map (fun i => ((partsList P₁ i i i).flatMap fun l₁ =>
        (partsList P₂ (n - i) (n - i) (n - i)).map fun l₂ => (l₁, l₂)).length)).sum =
        (L.map (fun i => (partsList P₁ i i i).length * (partsList P₂ (n - i) (n - i) (n - i)).length)).sum := by
      intro L; congr 1; apply List.map_congr_left; intro i _
      rw [List.length_flatMap]
      have : ((partsList P₁ i i i).map (fun l₁ =>
          ((partsList P₂ (n - i) (n - i) (n - i)).map (fun l₂ => (l₁, l₂))).length)).sum =
          ((partsList P₁ i i i).map (fun _ => (partsList P₂ (n - i) (n - i) (n - i)).length)).sum := by
        congr 1; apply List.map_congr_left; intro l₁ _; exact List.length_map _
      rw [this, list_sum_map_const]
    rw [hsum, ← sum_range_eq_list_sum]
  rw [← hpairs_len]
  have hpairs_nodup : pairs.Nodup := by
    unfold pairs
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro i _
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro l₁ _; exact (nodup_partsList P₂ _ _ _).map (fun _ _ h => (Prod.mk.inj h).2)
      · refine (nodup_partsList P₁ i i i).imp ?_
        intro a b hab x h1 h2
        simp only [List.mem_map] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h3⟩
        exact hab (Prod.mk.inj h3).1.symm
    · refine List.nodup_range.imp ?_
      intro i₁ i₂ hne p h1 h2
      simp only [List.mem_flatMap, List.mem_map] at h1 h2
      rcases h1 with ⟨l₁, hl₁, _, _, rfl⟩
      rcases h2 with ⟨l₁', hl₁', _, _, h3⟩
      have h1e := (mem_partsList_top.mp hl₁).2.2
      have h2e := (mem_partsList_top.mp hl₁').2.2
      have heq := (Prod.mk.inj h3).1
      rw [heq] at h2e; omega
  have hmem_pairs : ∀ p : List Nat × List Nat, p ∈ pairs ↔
      p.1.Pairwise (· ≥ ·) ∧ (∀ a ∈ p.1, 1 ≤ a ∧ P₁ a = true) ∧
      p.2.Pairwise (· ≥ ·) ∧ (∀ a ∈ p.2, 1 ≤ a ∧ P₂ a = true) ∧
      p.1.sum + p.2.sum = n := by
    intro ⟨l₁, l₂⟩
    simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq,
      mem_partsList_top]
    constructor
    · rintro ⟨i, hi, l₁', ⟨h1, h2, h3⟩, l₂', ⟨h4, h5, h6⟩, rfl, rfl⟩
      exact ⟨h1, h2, h4, h5, by omega⟩
    · rintro ⟨h1, h2, h4, h5, hsum⟩
      exact ⟨l₁.sum, by omega, l₁, ⟨h1, h2, rfl⟩, l₂, ⟨h4, h5, by omega⟩, rfl, rfl⟩
  -- Bijection pairs ↔ partsList (P₁ || P₂) via mergeDesc
  have hdisj_imp : ∀ a, P₁ a = true → P₂ a = false := fun a h1 => by
    have h := hdisj a; rw [h1] at h; cases h2 : P₂ a <;> simp_all
  have hdisj_imp2 : ∀ a, P₂ a = true → P₁ a = false := fun a h2 => by
    have h := hdisj a; rw [h2] at h; cases h1 : P₁ a <;> simp_all
  have hmap_nodup : (pairs.map (fun p => mergeDesc p.1 p.2)).Nodup := by
    refine List.nodup_map_iff_inj_on hpairs_nodup |>.mpr ?_
    intro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb heq
    rcases (hmem_pairs (a₁, a₂)).mp ha with ⟨_, ha1, _, ha2, _⟩
    rcases (hmem_pairs (b₁, b₂)).mp hb with ⟨_, hb1, _, hb2, _⟩
    have hf1 := congrArg (List.filter P₁) heq
    rw [filter_mergeDesc_left (fun x hx => (ha1 x hx).2) (fun y hy => hdisj_imp2 y (ha2 y hy).2),
      filter_mergeDesc_left (fun x hx => (hb1 x hx).2) (fun y hy => hdisj_imp2 y (hb2 y hy).2)] at hf1
    have hf2 := congrArg (List.filter P₂) heq
    rw [filter_mergeDesc_right (fun x hx => hdisj_imp x (ha1 x hx).2) (fun y hy => (ha2 y hy).2),
      filter_mergeDesc_right (fun x hx => hdisj_imp x (hb1 x hx).2) (fun y hy => (hb2 y hy).2)] at hf2
    exact Prod.ext hf1 hf2
  rw [← List.length_map (f := fun p : List Nat × List Nat => mergeDesc p.1 p.2)]
  refine nodup_length_eq_of_mem_iff (nodup_partsList _ n n n) hmap_nodup fun l => ?_
  rw [mem_partsList_top, List.mem_map]
  constructor
  · rintro ⟨hpw, hall, hsum⟩
    have hpart : ∀ a ∈ l, (P₁ a = true ∧ P₂ a = false) ∨ (P₁ a = false ∧ P₂ a = true) := fun a ha => by
      have hor := (hall a ha).2
      simp only [Bool.or_eq_true] at hor
      rcases hor with h1 | h2
      · exact Or.inl ⟨h1, hdisj_imp a h1⟩
      · exact Or.inr ⟨hdisj_imp2 a h2, h2⟩
    have hmerge := mergeDesc_filter hpw hpart
    refine ⟨(l.filter P₁, l.filter P₂), ?_, hmerge⟩
    rw [hmem_pairs]
    refine ⟨hpw.filter P₁, fun a ha => ?_, hpw.filter P₂, fun a ha => ?_, ?_⟩
    · rcases List.mem_filter.mp ha with ⟨hm, hp⟩
      exact ⟨(hall a hm).1, hp⟩
    · rcases List.mem_filter.mp ha with ⟨hm, hp⟩
      exact ⟨(hall a hm).1, hp⟩
    · rw [← mergeDesc_sum, hmerge, hsum]
  · rintro ⟨⟨l₁, l₂⟩, hp, rfl⟩
    rcases (hmem_pairs (l₁, l₂)).mp hp with ⟨hpw1, h1, hpw2, h2, hsum⟩
    refine ⟨pairwise_mergeDesc hpw1 hpw2, fun a ha => ?_, by rw [mergeDesc_sum, hsum]⟩
    rcases mem_mergeDesc.mp ha with ha1 | ha2
    · exact ⟨(h1 a ha1).1, by simp [(h1 a ha1).2]⟩
    · exact ⟨(h2 a ha2).1, by simp [(h2 a ha2).2]⟩

lemma partFPS_congr {P Q : Nat → Bool} (h : ∀ a, P a = Q a) : partFPS P = partFPS Q := by
  have heq : P = Q := funext h
  subst heq; rfl

theorem partFPS_single {a : Nat} (ha : 1 ≤ a) :
    partFPS (fun x => x == a) = geomFPS a := by
  funext n
  unfold partFPS geomFPS
  by_cases hdvd : a ∣ n
  · simp only [ha, hdvd, and_self, ↓reduceIte]
    have hlen : (partsList (fun x => x == a) n n n).length = 1 := by
      have hiff : ∀ l, l ∈ partsList (fun x => x == a) n n n ↔ l ∈ [List.replicate (n / a) a] := by
        intro l
        rw [mem_partsList_top, List.mem_singleton]
        constructor
        · rintro ⟨_, hall, hsum⟩
          have hall_eq : ∀ x ∈ l, x = a := fun x hx => by simpa using (hall x hx).2
          have hrep : l = List.replicate l.length a := by
            clear * - hall_eq
            induction l with
            | nil => rfl
            | cons x xs ih =>
              have hx : x = a := hall_eq x (by simp)
              subst x
              simp only [List.length_cons, List.replicate_succ]
              congr 1; exact ih (fun y hy => hall_eq y (List.mem_cons_of_mem a hy))
          have hmul : l.length * a = n := by
            have := congrArg List.sum hrep
            rw [list_sum_replicate_nat] at this
            omega
          have hlen_eq : l.length = n / a := by
            rw [← hmul, Nat.mul_div_cancel _ (by omega)]
          rw [hrep, hlen_eq]
        · rintro rfl
          refine ⟨?_, fun x hx => by rw [List.mem_replicate] at hx; simp [hx.2, ha], ?_⟩
          · clear * -
            induction (n / a) with
            | zero => simp
            | succ k ih =>
              simp only [List.replicate_succ, pairwise_ge_cons]
              exact ⟨fun x hx => by rw [List.mem_replicate] at hx; omega, ih⟩
          · rw [list_sum_replicate_nat, Nat.div_mul_cancel hdvd]
      exact nodup_length_eq_of_mem_iff (nodup_partsList _ n n n) (List.nodup_singleton _) hiff
    omega
  · simp only [ha, hdvd, and_false, ↓reduceIte]
    have hnil : partsList (fun x => x == a) n n n = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro l hl
      rcases mem_partsList_top.mp hl with ⟨_, hall, hsum⟩
      have hall_eq : ∀ x ∈ l, x = a := fun x hx => by simpa using (hall x hx).2
      have hmul : l.sum = l.length * a := by
        clear * - hall_eq
        induction l with
        | nil => simp
        | cons x xs ih =>
          have hx : x = a := hall_eq x (by simp)
          subst x
          simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
          have := ih (fun y hy => hall_eq y (List.mem_cons_of_mem a hy))
          omega
      exact hdvd ⟨l.length, by rw [Nat.mul_comm]; omega⟩
    simp [hnil]

theorem partFPS_remove_one {P : Nat → Bool} {a : Nat} (ha1 : 1 ≤ a) (hPa : P a = true) :
    partFPS P = div1Minus a (partFPS (fun x => P x && x != a)) := by
  have heq : partFPS P = partFPS (fun x => (x == a) || (P x && x != a)) := by
    refine partFPS_congr fun x => ?_
    by_cases hxa : x = a
    · subst hxa; simp [hPa]
    · have hne : (x != a) = true := bne_iff_ne.mpr hxa
      have hbeq : (x == a) = false := beq_false_of_ne hxa
      simp [hne, hbeq]
  rw [heq, partFPS_or_disjoint]
  · rw [partFPS_single ha1]; rfl
  · intro x
    by_cases hxa : x = a
    · subst hxa; simp
    · simp [hxa]

theorem partFPS_remove_list {P : Nat → Bool} : ∀ (S : List Nat),
    S.Nodup → (∀ a ∈ S, 1 ≤ a ∧ P a = true) →
    partFPS P = S.foldr div1Minus (partFPS (fun x => P x && !(x ∈ S)))
  | [], _, _ => by
    simp only [List.foldr_nil, List.not_mem_nil, decide_false, Bool.not_false, Bool.and_true]
  | a :: S, hnd, hall => by
    rw [List.nodup_cons] at hnd
    have ha := hall a (by simp)
    have h1 := partFPS_remove_one ha.1 ha.2
    have hrec := partFPS_remove_list (P := fun x => P x && x != a) S hnd.2 (fun b hb => by
      have hb' := hall b (List.mem_cons_of_mem a hb)
      have hne : b ≠ a := fun heq => hnd.1 (heq ▸ hb)
      exact ⟨hb'.1, by simp [hb'.2, hne]⟩)
    rw [h1, hrec, List.foldr_cons]
    congr 1
    refine congrArg (S.foldr div1Minus) (partFPS_congr fun x => ?_)
    by_cases hxa : x = a <;> by_cases hxS : x ∈ S <;> simp [hxa, hxS]

theorem partFPS_remove_list_mul {P : Nat → Bool} (S : List Nat)
    (hnd : S.Nodup) (hall : ∀ a ∈ S, 1 ≤ a ∧ P a = true) :
    partFPS (fun x => P x && !(x ∈ S)) = S.foldr mul1Minus (partFPS P) := by
  rw [partFPS_remove_list S hnd hall]
  have hcancel : ∀ (T : List Nat) (g : FPS), (∀ a ∈ T, 1 ≤ a) →
      T.foldr mul1Minus (T.foldr div1Minus g) = g := by
    intro T; induction T with
    | nil => intro _ _; rfl
    | cons a T ih =>
      intro g hT
      simp only [List.foldr_cons]
      have ha := hT a (by simp)
      have hcomm : ∀ (U : List Nat) (f : FPS),
          U.foldr mul1Minus (div1Minus a f) = div1Minus a (U.foldr mul1Minus f) := by
        intro U; induction U with
        | nil => intro _; rfl
        | cons b U ihU =>
          intro f; simp only [List.foldr_cons]
          rw [ihU, div1Minus, mul1Minus_mulFPS_right]; rfl
      rw [hcomm, mul1Minus_div1Minus ha]
      exact ih g (fun b hb => hT b (List.mem_cons_of_mem a hb))
  exact (hcancel S _ (fun a ha => (hall a ha).1)).symm

/-! ## Section 3: Box partitions (`boxGen`, `boxFPS`), Pascal identities, ratios, and q-binomial -/

/-- Nonincreasing lists of length `h` with entries in `{0, ..., d}` summing to `n`. -/
def boxGen : Nat → Nat → Nat → List (List Nat)
  | 0, _, n => if n = 0 then [[]] else []
  | h + 1, d, n =>
    ((List.range (d + 1)).filter (fun a => decide (a ≤ n))).flatMap
      (fun a => (boxGen h a (n - a)).map (a :: ·))

def boxFPS (h d : Nat) : FPS := fun n => ((boxGen h d n).length : Int)

lemma mem_boxGen {h d n : Nat} {xs : List Nat} :
    xs ∈ boxGen h d n ↔
      xs.length = h ∧ xs.Pairwise (· ≥ ·) ∧ (∀ x ∈ xs, x ≤ d) ∧ xs.sum = n := by
  induction h generalizing d n xs with
  | zero =>
    unfold boxGen
    split_ifs with hn
    · subst hn
      simp only [List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
    · simp only [List.not_mem_nil, false_iff]
      rintro ⟨hlen, _, _, hsum⟩
      rw [List.eq_nil_of_length_eq_zero hlen] at hsum
      simp at hsum; omega
  | succ h ih =>
    simp only [boxGen, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq,
      List.mem_map]
    constructor
    · rintro ⟨a, ⟨ha_lt, ha_le⟩, tl, htl, rfl⟩
      rcases ih.mp htl with ⟨hlen, hpw, hall, hsum⟩
      refine ⟨by simp [hlen], pairwise_ge_cons.mpr ⟨hall, hpw⟩, fun x hx => ?_, by simp [hsum]; omega⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact Nat.le_trans (hall x hx') (by omega)
    · rintro ⟨hlen, hpw, hall, hsum⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl =>
        rcases pairwise_ge_cons.mp hpw with ⟨hle, hpw'⟩
        have ha := hall a (by simp)
        simp only [List.sum_cons, List.length_cons] at hsum hlen
        refine ⟨a, ⟨by omega, by omega⟩, tl, ih.mpr ⟨by omega, hpw', hle, by omega⟩, rfl⟩

lemma nodup_boxGen (h d n : Nat) : (boxGen h d n).Nodup := by
  induction h generalizing d n with
  | zero => unfold boxGen; split_ifs <;> simp
  | succ h ih =>
    simp only [boxGen]
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro a _; exact (ih a (n - a)).map (fun _ _ e => (List.cons.inj e).2)
    · refine (List.nodup_range.filter _).imp ?_
      intro a b hab l h1 h2
      simp only [List.mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h3⟩
      exact hab (List.cons.inj h3).1.symm

lemma boxFPS_zero_left (d : Nat) : boxFPS 0 d = oneFPS := by
  funext n; unfold boxFPS boxGen oneFPS; split_ifs <;> rfl

lemma boxFPS_zero_right (h : Nat) : boxFPS h 0 = oneFPS := by
  funext n; unfold boxFPS oneFPS
  by_cases hn : n = 0
  · subst hn; simp only [↓reduceIte]
    have hlen : (boxGen h 0 0).length = 1 := by
      refine nodup_length_eq_of_mem_iff (nodup_boxGen h 0 0) (List.nodup_singleton (List.replicate h 0)) fun xs => ?_
      rw [mem_boxGen, List.mem_singleton]
      constructor
      · rintro ⟨hlen, _, hall, _⟩
        have hall0 : ∀ x ∈ xs, x = 0 := fun x hx => Nat.le_zero.mp (hall x hx)
        clear * - hlen hall0
        induction xs generalizing h with
        | nil => subst hlen; rfl
        | cons x tl ih =>
          have hx : x = 0 := hall0 x (by simp)
          subst hx
          cases h with
          | zero => simp at hlen
          | succ h =>
            simp only [List.replicate_succ]
            congr 1; exact ih h (by simp at hlen; exact hlen) (fun y hy => hall0 y (List.mem_cons_of_mem 0 hy))
      · rintro rfl
        refine ⟨List.length_replicate, ?_, fun x hx => by rw [List.mem_replicate] at hx; omega, by simp⟩
        clear * -
        induction h with
        | zero => simp
        | succ k ih =>
          simp only [List.replicate_succ, pairwise_ge_cons]
          exact ⟨fun x hx => by rw [List.mem_replicate] at hx; omega, ih⟩
    omega
  · simp only [hn, ↓reduceIte]
    have hnil : boxGen h 0 n = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro xs hxs
      rcases mem_boxGen.mp hxs with ⟨_, _, hall, hsum⟩
      have hz : xs.sum = 0 := list_sum_eq_zero fun x hx => Nat.le_zero.mp (hall x hx)
      omega
    simp [hnil]

lemma boxFPS_eq_zero_of_gt {h d n : Nat} (hgt : h * d < n) : boxFPS h d n = 0 := by
  unfold boxFPS
  have hnil : boxGen h d n = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro xs hxs
    rcases mem_boxGen.mp hxs with ⟨hlen, _, hall, hsum⟩
    have hle : xs.sum ≤ xs.length * d := by
      clear * - hall
      induction xs with
      | nil => simp
      | cons x tl ih =>
        simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
        have := hall x (by simp)
        have := ih (fun y hy => hall y (List.mem_cons_of_mem x hy))
        omega
    rw [hlen] at hle
    omega
  simp [hnil]

/-- **Pascal 1** (split on largest part `≤ d` vs `= d + 1`):
`G_{h+1, d+1}(x) = G_{h+1, d}(x) + x^{d+1} G_{h, d+1}(x)`. -/
theorem boxFPS_pascal1 (h d : Nat) :
    boxFPS (h + 1) (d + 1) = addFPS (boxFPS (h + 1) d) (shiftFPS (d + 1) (boxFPS h (d + 1))) := by
  funext n
  unfold boxFPS addFPS shiftFPS
  by_cases hdn : d + 1 ≤ n
  · simp only [hdn, ↓reduceIte]
    norm_cast
    let rhs := boxGen (h + 1) d n ++ (boxGen h (d + 1) (n - (d + 1))).map ((d + 1) :: ·)
    have hrhs_len : rhs.length = (boxGen (h + 1) d n).length + (boxGen h (d + 1) (n - (d + 1))).length := by
      simp [rhs]
    rw [← hrhs_len]
    have hrhs_nd : rhs.Nodup := by
      refine List.nodup_append.mpr ⟨nodup_boxGen _ _ _,
        (nodup_boxGen _ _ _).map (fun _ _ e => (List.cons.inj e).2), ?_⟩
      intro xs hxs1 ys hys2 heq
      subst heq
      simp only [List.mem_map] at hys2
      rcases hys2 with ⟨tl, _, rfl⟩
      have := (mem_boxGen.mp hxs1).2.2.1 (d + 1) (by simp)
      omega
    refine nodup_length_eq_of_mem_iff (nodup_boxGen _ _ _) hrhs_nd fun xs => ?_
    simp only [rhs, List.mem_append, List.mem_map, mem_boxGen]
    constructor
    · rintro ⟨hlen, hpw, hall, hsum⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl =>
        rcases pairwise_ge_cons.mp hpw with ⟨hle, hpw'⟩
        have ha := hall a (by simp)
        by_cases had : a ≤ d
        · left
          refine ⟨hlen, hpw, fun x hx => ?_, hsum⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact had
          · exact Nat.le_trans (hle x hx') had
        · right
          have haeq : a = d + 1 := by omega
          subst haeq
          simp only [List.length_cons, List.sum_cons] at hlen hsum
          exact ⟨tl, ⟨by omega, hpw', hle, by omega⟩, rfl⟩
    · rintro (⟨hlen, hpw, hall, hsum⟩ | ⟨tl, ⟨hlen, hpw, hall, hsum⟩, rfl⟩)
      · exact ⟨hlen, hpw, fun x hx => Nat.le_succ_of_le (hall x hx), hsum⟩
      · refine ⟨by simp [hlen], pairwise_ge_cons.mpr ⟨hall, hpw⟩, fun x hx => ?_, by simp [hsum]; omega⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_refl _
        · exact hall x hx'
  · simp only [hdn, ↓reduceIte, add_zero]
    norm_cast
    refine nodup_length_eq_of_mem_iff (nodup_boxGen _ _ _) (nodup_boxGen _ _ _) fun xs => ?_
    simp only [mem_boxGen]
    constructor
    · rintro ⟨hlen, hpw, hall, hsum⟩
      refine ⟨hlen, hpw, fun x hx => ?_, hsum⟩
      have hle := sum_ge_mem hx
      omega
    · rintro ⟨hlen, hpw, hall, hsum⟩
      exact ⟨hlen, hpw, fun x hx => Nat.le_succ_of_le (hall x hx), hsum⟩

private lemma pairwise_map_add_one {xs : List Nat} (hpw : xs.Pairwise (· ≥ ·)) :
    (xs.map (· + 1)).Pairwise (· ≥ ·) := by
  rw [List.pairwise_map]; exact hpw.imp (fun h => by omega)

private lemma pairwise_map_sub_one {xs : List Nat} (hpw : xs.Pairwise (· ≥ ·)) :
    (xs.map (· - 1)).Pairwise (· ≥ ·) := by
  rw [List.pairwise_map]; exact hpw.imp (fun h => by omega)

private lemma sum_map_add_one (xs : List Nat) : (xs.map (· + 1)).sum = xs.sum + xs.length := by
  induction xs with
  | nil => simp
  | cons x tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

private lemma sum_map_sub_one {xs : List Nat} (hpos : ∀ x ∈ xs, 1 ≤ x) :
    (xs.map (· - 1)).sum + xs.length = xs.sum := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    have hx := hpos x (by simp)
    have htl := ih (fun y hy => hpos y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons] at htl ⊢
    omega

private lemma pairwise_append_zero {xs : List Nat} (hpw : xs.Pairwise (· ≥ ·)) :
    (xs ++ [0]).Pairwise (· ≥ ·) := by
  rw [List.pairwise_append]
  exact ⟨hpw, by simp, fun a _ b hb => by simp at hb; omega⟩

/-- **Pascal 2** (split on smallest part `= 0` vs `≥ 1`):
`G_{h+1, d+1}(x) = G_{h, d+1}(x) + x^{h+1} G_{h+1, d}(x)`. -/
theorem boxFPS_pascal2 (h d : Nat) :
    boxFPS (h + 1) (d + 1) = addFPS (boxFPS h (d + 1)) (shiftFPS (h + 1) (boxFPS (h + 1) d)) := by
  funext n
  unfold boxFPS addFPS shiftFPS
  by_cases hhn : h + 1 ≤ n
  · simp only [hhn, ↓reduceIte]
    norm_cast
    let rhs := (boxGen h (d + 1) n).map (· ++ [0]) ++ (boxGen (h + 1) d (n - (h + 1))).map (List.map (· + 1))
    have hrhs_len : rhs.length = (boxGen h (d + 1) n).length + (boxGen (h + 1) d (n - (h + 1))).length := by
      simp [rhs]
    rw [← hrhs_len]
    have hrhs_nd : rhs.Nodup := by
      refine List.nodup_append.mpr ⟨
        (nodup_boxGen _ _ _).map (fun _ _ e => List.append_inj_left' e rfl),
        (nodup_boxGen _ _ _).map (fun a b e => List.map_injective_iff.mpr (fun _ _ h => by omega) e), ?_⟩
      intro xs h1 ys h2 heq
      subst heq
      simp only [List.mem_map] at h1 h2
      rcases h1 with ⟨u, _, rfl⟩
      rcases h2 with ⟨v, _, hEq⟩
      have h0 : 0 ∈ u ++ [0] := by simp
      rw [← hEq, List.mem_map] at h0
      rcases h0 with ⟨y, _, hy⟩; omega
    refine nodup_length_eq_of_mem_iff (nodup_boxGen _ _ _) hrhs_nd fun xs => ?_
    simp only [rhs, List.mem_append, List.mem_map, mem_boxGen]
    constructor
    · rintro ⟨hlen, hpw, hall, hsum⟩
      by_cases h0 : 0 ∈ xs
      · left
        -- Since xs is nonincreasing and 0 ∈ xs, the last element is 0!
        have hne : xs ≠ [] := fun e => by subst e; simp at hlen
        have hlast_eq : xs = xs.dropLast ++ [xs.getLast hne] := (List.dropLast_append_getLast hne).symm
        have hlast0 : xs.getLast hne = 0 := by
          rw [hlast_eq] at hpw h0
          rcases List.mem_append.mp h0 with hdl | hgl
          · have hpw_app := List.pairwise_append.mp hpw
            have := hpw_app.2.2 0 hdl (xs.getLast hne) (by simp)
            omega
          · simp at hgl; exact hgl.symm
        rw [hlast0] at hlast_eq
        refine ⟨xs.dropLast, ⟨?_, ?_, fun x hx => hall x (hlast_eq ▸ List.mem_append_left _ hx), ?_⟩, hlast_eq.symm⟩
        · have := List.length_dropLast (xs := xs); omega
        · rw [hlast_eq] at hpw; exact (List.pairwise_append.mp hpw).1
        · have := congrArg List.sum hlast_eq; simp at this; omega
      · right
        have hpos : ∀ x ∈ xs, 1 ≤ x := fun x hx => by
          by_contra hlt; exact h0 (show x = 0 by omega ▸ hx)
        refine ⟨xs.map (· - 1), ⟨by simp [hlen], pairwise_map_sub_one hpw, fun y hy => ?_, ?_⟩, ?_⟩
        · rw [List.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩
          have := hall x hx; have := hpos x hx; omega
        · have := sum_map_sub_one hpos; omega
        · rw [List.map_map]
          have : ((· + 1) ∘ (· - 1)) = fun x => if 1 ≤ x then x else 1 := by
            funext x; dsimp; split_ifs <;> omega
          clear * - hpos
          induction xs with
          | nil => rfl
          | cons x tl ih =>
            have hx := hpos x (by simp)
            simp only [List.map_cons, Function.comp_apply]
            congr 1
            · omega
            · exact ih (fun y hy => hpos y (List.mem_cons_of_mem x hy))
    · rintro (⟨u, ⟨hlen, hpw, hall, hsum⟩, rfl⟩ | ⟨v, ⟨hlen, hpw, hall, hsum⟩, rfl⟩)
      · refine ⟨by simp [hlen], pairwise_append_zero hpw, fun x hx => ?_, by simp [hsum]⟩
        rcases List.mem_append.mp hx with h | h
        · exact hall x h
        · simp at h; omega
      · refine ⟨by simp [hlen], pairwise_map_add_one hpw, fun y hy => ?_, ?_⟩
        · rw [List.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩
          have := hall x hx; omega
        · rw [sum_map_add_one, hsum, hlen]; omega
  · simp only [hhn, ↓reduceIte, add_zero]
    norm_cast
    let rhs := (boxGen h (d + 1) n).map (· ++ [0])
    have hrhs_len : rhs.length = (boxGen h (d + 1) n).length := by simp [rhs]
    rw [← hrhs_len]
    have hrhs_nd : rhs.Nodup := (nodup_boxGen _ _ _).map (fun _ _ e => List.append_inj_left' e rfl)
    refine nodup_length_eq_of_mem_iff (nodup_boxGen _ _ _) hrhs_nd fun xs => ?_
    simp only [rhs, List.mem_map, mem_boxGen]
    constructor
    · rintro ⟨hlen, hpw, hall, hsum⟩
      have h0 : 0 ∈ xs := by
        by_contra hno
        have hpos : ∀ x ∈ xs, 1 ≤ x := fun x hx => by
          by_contra hlt; exact hno (show x = 0 by omega ▸ hx)
        have hge : xs.length ≤ xs.sum := by
          clear * - hpos
          induction xs with
          | nil => simp
          | cons x tl ih =>
            have hx := hpos x (by simp)
            have := ih (fun y hy => hpos y (List.mem_cons_of_mem x hy))
            simp; omega
        omega
      have hne : xs ≠ [] := fun e => by subst e; simp at hlen
      have hlast_eq : xs = xs.dropLast ++ [xs.getLast hne] := (List.dropLast_append_getLast hne).symm
      have hlast0 : xs.getLast hne = 0 := by
        rw [hlast_eq] at hpw h0
        rcases List.mem_append.mp h0 with hdl | hgl
        · have hpw_app := List.pairwise_append.mp hpw
          have := hpw_app.2.2 0 hdl (xs.getLast hne) (by simp)
          omega
        · simp at hgl; exact hgl.symm
      rw [hlast0] at hlast_eq
      refine ⟨xs.dropLast, ⟨by have := List.length_dropLast (xs := xs); omega,
        by rw [hlast_eq] at hpw; exact (List.pairwise_append.mp hpw).1,
        fun x hx => hall x (hlast_eq ▸ List.mem_append_left _ hx),
        by have := congrArg List.sum hlast_eq; simp at this; omega⟩, hlast_eq.symm⟩
    · rintro ⟨u, ⟨hlen, hpw, hall, hsum⟩, rfl⟩
      refine ⟨by simp [hlen], pairwise_append_zero hpw, fun x hx => ?_, by simp [hsum]⟩
      rcases List.mem_append.mp hx with h | h
      · exact hall x h
      · simp at h; omega

/-- **Ratio identity 1**: `(1 - x^{h+1}) G_{h+1, d}(x) = (1 - x^{d+1}) G_{h, d+1}(x)`. -/
theorem boxFPS_ratio_swap (h d : Nat) :
    mul1Minus (h + 1) (boxFPS (h + 1) d) = mul1Minus (d + 1) (boxFPS h (d + 1)) := by
  have h1 := boxFPS_pascal1 h d
  have h2 := boxFPS_pascal2 h d
  funext n
  have heq := congrFun (h1.symm.trans h2) n
  unfold addFPS shiftFPS at heq
  unfold mul1Minus
  linarith

/-- **Ratio identity 2**: `(1 - x^{d+1}) G_{h, d+1}(x) = (1 - x^{h+d+1}) G_{h, d}(x)`. -/
theorem boxFPS_ratio_d (h d : Nat) :
    mul1Minus (d + 1) (boxFPS h (d + 1)) = mul1Minus (h + d + 1) (boxFPS h d) := by
  cases h with
  | zero =>
    rw [boxFPS_zero_left, boxFPS_zero_left]
    simp only [Nat.zero_add]
  | succ h =>
    have hp := boxFPS_pascal1 h d
    have hs := boxFPS_ratio_swap h d
    funext n
    have hmul : mul1Minus (d + 1) (boxFPS (h + 1) (d + 1)) =
        addFPS (mul1Minus (d + 1) (boxFPS (h + 1) d))
          (shiftFPS (d + 1) (mul1Minus (d + 1) (boxFPS h (d + 1)))) := by
      rw [hp, mul1Minus_add, mul1Minus_shift]
    rw [← hs] at hmul
    have hlin := congrFun hmul n
    unfold addFPS shiftFPS mul1Minus at hlin
    unfold mul1Minus
    by_cases h1 : d + 1 ≤ n
    · by_cases h2 : h + 1 ≤ n - (d + 1)
      · have h3 : h + 1 + d + 1 ≤ n := by omega
        have hsub : n - (d + 1) - (h + 1) = n - (h + 1 + d + 1) := by omega
        simp only [h1, h2, h3, ↓reduceIte, hsub] at hlin ⊢
        linarith
      · have h3 : ¬ h + 1 + d + 1 ≤ n := by omega
        simp only [h1, h2, h3, ↓reduceIte] at hlin ⊢
        linarith
    · have h3 : ¬ h + 1 + d + 1 ≤ n := by omega
      simp only [h1, h3, ↓reduceIte] at hlin ⊢
      linarith

/-- **q-Binomial theorem**:
`∏_{i=0}^{d-1} (1 - q^{m + 2i}) = ∑_{r=0}^d (-1)^r q^{rm + r(r-1)} G_{r, d-r}(q^2)`. -/
theorem prod_mul1Minus_odd (m d : Nat) :
    (List.range d).foldr (fun i acc => mul1Minus (m + 2 * i) acc) oneFPS =
      fun n => ∑ r ∈ Finset.range (d + 1),
        scaleFPS ((-1 : Int) ^ r) (shiftFPS (r * m + r * (r - 1)) (subQ2 (boxFPS r (d - r)))) n := by
  induction d with
  | zero =>
    funext n
    simp [scaleFPS, shiftFPS, boxFPS_zero_left, subQ2_one]
  | succ d ih =>
    have hfold : (List.range (d + 1)).foldr (fun i acc => mul1Minus (m + 2 * i) acc) oneFPS =
        mul1Minus (m + 2 * d) ((List.range d).foldr (fun i acc => mul1Minus (m + 2 * i) acc) oneFPS) := by
      rw [List.range_succ, List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil]
      clear * -
      induction (List.range d) with
      | nil => rfl
      | cons x xs ihx =>
        simp only [List.foldr_cons]
        rw [ihx, mul1Minus_comm]
    rw [hfold, ih]
    funext n
    -- Expand mul1Minus (m + 2*d) over the sum
    have hlin : mul1Minus (m + 2 * d)
        (fun k => ∑ r ∈ Finset.range (d + 1),
          scaleFPS ((-1 : Int) ^ r) (shiftFPS (r * m + r * (r - 1)) (subQ2 (boxFPS r (d - r)))) k) n =
        (∑ r ∈ Finset.range (d + 1),
          scaleFPS ((-1 : Int) ^ r) (shiftFPS (r * m + r * (r - 1)) (subQ2 (boxFPS r (d - r)))) n) -
        (∑ r ∈ Finset.range (d + 1),
          scaleFPS ((-1 : Int) ^ r) (shiftFPS (r * m + r * (r - 1) + (m + 2 * d)) (subQ2 (boxFPS r (d - r)))) n) := by
      unfold mul1Minus
      by_cases hmd : m + 2 * d ≤ n
      · simp only [hmd, ↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        unfold scaleFPS shiftFPS
        split_ifs with h1 h2
        · congr 2; omega
        · omega
        · omega
        · rfl
      · simp only [hmd, ↓reduceIte]
        congr 1
        symm
        refine Finset.sum_eq_zero fun r _ => ?_
        unfold scaleFPS shiftFPS
        have hno : ¬ r * m + r * (r - 1) + (m + 2 * d) ≤ n := by omega
        simp [hno]
    rw [hlin]
    -- Reindex second sum by r' = r + 1 ∈ {1, ..., d+1}
    let A (r : Nat) : Int :=
      scaleFPS ((-1 : Int) ^ r) (shiftFPS (r * m + r * (r - 1)) (subQ2 (boxFPS r (d - r)))) n
    let B (r : Nat) : Int :=
      scaleFPS ((-1 : Int) ^ r) (shiftFPS (r * m + r * (r - 1) + (m + 2 * d)) (subQ2 (boxFPS r (d - r)))) n
    let C (r : Nat) : Int :=
      scaleFPS ((-1 : Int) ^ r) (shiftFPS (r * m + r * (r - 1)) (subQ2 (boxFPS r (d + 1 - r)))) n
    change (∑ r ∈ Finset.range (d + 1), A r) - (∑ r ∈ Finset.range (d + 1), B r) =
      ∑ r ∈ Finset.range (d + 2), C r
    rw [Finset.sum_range_succ' C (d + 1), Finset.sum_range_succ' A d, Finset.sum_range_succ B d]
    -- Split into r = 0, 1 ≤ r ≤ d, and r = d + 1
    have h0 : A 0 = C 0 := by
      simp [A, C, boxFPS_zero_left]
    have htop : - B d = C (d + 1) := by
      simp only [B, C, Nat.sub_self, boxFPS_zero_right]
      have hexp : d * m + d * (d - 1) + (m + 2 * d) = (d + 1) * m + (d + 1) * d := by
        cases d with
        | zero => simp
        | succ d' => simp only [Nat.add_sub_cancel]; ring
      simp only [Nat.add_sub_cancel, scaleFPS, ← hexp, pow_succ]
      ring
    have hmid : ∀ r ∈ Finset.range d, A (r + 1) - B r = C (r + 1) := by
      intro r hr
      have hrd : r < d := Finset.mem_range.mp hr
      have hsub1 : d + 1 - (r + 1) = (d - 1 - r) + 1 := by omega
      have hsub2 : d - (r + 1) = d - 1 - r := by omega
      have hsub3 : d - r = (d - 1 - r) + 1 := by omega
      have hpas := boxFPS_pascal1 r (d - 1 - r)
      have hq2 := congrArg subQ2 hpas
      rw [subQ2_add, subQ2_shift] at hq2
      have hval := congrFun hq2 (n - ((r + 1) * m + (r + 1) * r))
      have hexp2 : r * m + r * (r - 1) + (m + 2 * d) =
          (r + 1) * m + (r + 1) * r + 2 * (d - 1 - r + 1) := by
        have h1 : 2 * (d - 1 - r + 1) = 2 * d - 2 * r := by omega
        cases r with
        | zero => simp; omega
        | succ r' =>
          have : (r' + 1) * (r' + 1 - 1) = (r' + 1) * r' := by simp
          rw [this, h1]
          zify [show 2 * (r' + 1) ≤ 2 * d by omega]
          ring
      simp only [A, B, C, Nat.add_sub_cancel, hsub1, hsub2, hsub3, scaleFPS, pow_succ]
      unfold shiftFPS
      rw [hexp2]
      by_cases hle1 : (r + 1) * m + (r + 1) * r ≤ n
      · simp only [hle1, ↓reduceIte]
        unfold addFPS shiftFPS at hval
        by_cases hle2 : 2 * (d - 1 - r + 1) ≤ n - ((r + 1) * m + (r + 1) * r)
        · have hle3 : (r + 1) * m + (r + 1) * r + 2 * (d - 1 - r + 1) ≤ n := by omega
          have hsubn : n - ((r + 1) * m + (r + 1) * r + 2 * (d - 1 - r + 1)) =
              n - ((r + 1) * m + (r + 1) * r) - 2 * (d - 1 - r + 1) := by omega
          simp only [hle2, hle3, ↓reduceIte, hsubn] at hval ⊢
          rw [hval]; ring
        · have hle3 : ¬ (r + 1) * m + (r + 1) * r + 2 * (d - 1 - r + 1) ≤ n := by omega
          simp only [hle2, hle3, ↓reduceIte] at hval ⊢
          rw [hval]; ring
      · have hle3 : ¬ (r + 1) * m + (r + 1) * r + 2 * (d - 1 - r + 1) ≤ n := by omega
        simp only [hle1, hle3, ↓reduceIte]
        ring
    have hsum_mid : (∑ r ∈ Finset.range d, A (r + 1)) - (∑ r ∈ Finset.range d, B r) =
        ∑ r ∈ Finset.range d, C (r + 1) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl hmid
    rw [Finset.sum_range_succ (fun r => C (r + 1)) d]
    linarith

/-! ## Section 4: Marked-cell bijection and Eq. (7.1) -/

/-- The `(A, r)` numerator term of `B_H / P` in Eq. (7.1). -/
def bNumTerm (H A r : Nat) : FPS :=
  let d := A / 2
  let h := H - 1 - A
  let m0 := if A % 2 = 0 then 1 else 3
  let E := h + 1 + r
  scaleFPS ((-1 : Int) ^ r)
    (shiftFPS (2 * d + r * (r - 1) + m0 * E)
      (subQ2 (mulFPS (boxFPS h d) (boxFPS r (d - r)))))

/-- `B_H / P` as an explicit finite sum of periodic-denominator terms (Eq. 7.1). -/
def bRatioFPS (H : Nat) : FPS := fun n =>
  ∑ A ∈ Finset.range H, ∑ r ∈ Finset.range (A / 2 + 1),
    div1Minus (2 * (H - 1 - A + 1 + r)) (bNumTerm H A r) n

/-- Odd integers `≥ w`. -/
def oddGeB (w : Nat) (a : Nat) : Bool := a % 2 == 1 && decide (w ≤ a)

/-- Tests whether the natural number `a` is odd and `< m`. -/
def oddLtB (m : Nat) (a : Nat) : Bool := a % 2 == 1 && decide (a < m)

/-- The `d` terms `m, m+2, ..., m + 2*(d-1)`; for odd `m`, the odd parts missing from the product. -/
def missingOdds (m d : Nat) : List Nat := (List.range d).map (fun i => m + 2 * i)

lemma nodup_missingOdds (m d : Nat) : (missingOdds m d).Nodup :=
  List.nodup_range.map (fun _ _ h => by omega)

lemma oddGe_mul_oddLt {m d : Nat} (hm_odd : m % 2 = 1) :
    mulFPS (partFPS (oddGeB (m + 2 * d))) (partFPS (oddLtB m)) =
      (List.range d).foldr (fun i acc => mul1Minus (m + 2 * i) acc) oddPartsFPS := by
  have hdisj : ∀ a, !(oddGeB (m + 2 * d) a && oddLtB m a) = true := fun a => by
    unfold oddGeB oddLtB
    by_cases h1 : a % 2 = 1 <;> by_cases h2 : m + 2 * d ≤ a <;> by_cases h3 : a < m <;> simp_all <;> omega
  rw [← partFPS_or_disjoint hdisj]
  have hrem := partFPS_remove_list_mul (P := isOddB) (missingOdds m d) (nodup_missingOdds m d) (fun a ha => by
    simp only [missingOdds, List.mem_map, List.mem_range] at ha
    rcases ha with ⟨i, _, rfl⟩
    exact ⟨by omega, by simp [isOddB]; omega⟩)
  have hfold : (missingOdds m d).foldr mul1Minus oddPartsFPS =
      (List.range d).foldr (fun i acc => mul1Minus (m + 2 * i) acc) oddPartsFPS := by
    unfold missingOdds oddPartsFPS
    rw [List.foldr_map]
  rw [← hfold]
  unfold oddPartsFPS
  rw [← hrem]
  refine partFPS_congr fun a => ?_
  unfold oddGeB oddLtB isOddB missingOdds
  by_cases ha : a % 2 = 1
  · simp only [ha, beq_self_eq_true, Bool.true_and, List.mem_map, List.mem_range]
    by_cases hlt : a < m
    · have hge : ¬ m + 2 * d ≤ a := by omega
      have hnot : ¬ ∃ i < d, m + 2 * i = a := by rintro ⟨i, _, hi⟩; omega
      simp [hlt, hge, hnot]
    · by_cases hge : m + 2 * d ≤ a
      · have hnot : ¬ ∃ i < d, m + 2 * i = a := by rintro ⟨i, hi, heq⟩; omega
        simp [hlt, hge, hnot]
      · have hex : ∃ i < d, m + 2 * i = a := ⟨(a - m) / 2, by omega, by omega⟩
        simp [hlt, hge, hex]
  · have hba : (a % 2 == 1) = false := beq_false_of_ne ha
    simp [hba]

/-- The nonincreasing lists of `h` parts from `m, m+2, ..., m + 2*d` with sum `n`; for odd `m` these
are the odd parts in `[m, m + 2*d]`. -/
def midList (h m d n : Nat) : List (List Nat) :=
  if m * h ≤ n ∧ (n - m * h) % 2 = 0 then
    (boxGen h d ((n - m * h) / 2)).map (List.map (fun x => m + 2 * x))
  else []

lemma mem_midList {h m d n : Nat} (hm_odd : m % 2 = 1) {M : List Nat} :
    M ∈ midList h m d n ↔
      M.length = h ∧ M.Pairwise (· ≥ ·) ∧ (∀ a ∈ M, a % 2 = 1 ∧ m ≤ a ∧ a ≤ m + 2 * d) ∧ M.sum = n := by
  unfold midList
  have hsum_map : ∀ xs : List Nat, (xs.map (fun x => m + 2 * x)).sum = m * xs.length + 2 * xs.sum := by
    intro xs; induction xs with
    | nil => simp
    | cons x tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
  split_ifs with hcond
  · simp only [List.mem_map, mem_boxGen]
    constructor
    · rintro ⟨xs, ⟨hlen, hpw, hall, hsum⟩, rfl⟩
      refine ⟨by simp [hlen], ?_, fun a ha => ?_, ?_⟩
      · rw [List.pairwise_map]; exact hpw.imp (fun h => by omega)
      · rw [List.mem_map] at ha; rcases ha with ⟨x, hx, rfl⟩
        have := hall x hx; omega
      · rw [hsum_map, hlen, hsum]; omega
    · rintro ⟨hlen, hpw, hall, hsum⟩
      refine ⟨M.map (fun a => (a - m) / 2), ⟨by simp [hlen], ?_, fun x hx => ?_, ?_⟩, ?_⟩
      · rw [List.pairwise_map]; exact hpw.imp (fun h => by omega)
      · rw [List.mem_map] at hx; rcases hx with ⟨a, ha, rfl⟩
        have := hall a ha; omega
      · have h2 : 2 * (M.map (fun a => (a - m) / 2)).sum + m * M.length = M.sum := by
          clear * - hall hm_odd
          induction M with
          | nil => simp
          | cons a tl ih =>
            have ha := hall a (by simp)
            have := ih (fun b hb => hall b (List.mem_cons_of_mem a hb))
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at this ⊢
            omega
        rw [hlen, hsum] at h2; omega
      · rw [List.map_map]
        clear * - hall hm_odd
        induction M with
        | nil => rfl
        | cons a tl ih =>
          have ha := hall a (by simp)
          simp only [List.map_cons, Function.comp_apply]
          congr 1
          · omega
          · exact ih (fun b hb => hall b (List.mem_cons_of_mem a hb))
  · simp only [List.not_mem_nil, false_iff]
    rintro ⟨hlen, _, hall, hsum⟩
    have h2 : 2 * (M.map (fun a => (a - m) / 2)).sum + m * M.length = M.sum := by
      clear * - hall hm_odd
      induction M with
      | nil => simp
      | cons a tl ih =>
        have ha := hall a (by simp)
        have := ih (fun b hb => hall b (List.mem_cons_of_mem a hb))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at this ⊢
        omega
    rw [hlen, hsum] at h2; omega

lemma nodup_midList (h m d n : Nat) : (midList h m d n).Nodup := by
  unfold midList; split_ifs
  · exact (nodup_boxGen _ _ _).map (List.map_injective_iff.mpr (fun _ _ h => by omega))
  · simp

lemma midFPS_eq (h m d : Nat) :
    (fun n => ((midList h m d n).length : Int)) = shiftFPS (m * h) (subQ2 (boxFPS h d)) := by
  funext n; unfold midList shiftFPS subQ2 boxFPS
  split_ifs with h1 h2 h3 <;> simp_all

/-- Single fixed `(A, m)` contribution to `b H n`, summed over `U, M, L`. -/
def markedAtAM (H A m n : Nat) : List (List Nat × List Nat × List Nat) :=
  let d := A / 2
  let h := H - 1 - A
  let w := m + 2 * d
  if w ≤ n then
    (List.range (n - w + 1)).flatMap fun sM =>
      (List.range (n - w - sM + 1)).flatMap fun sU =>
        (midList h m d sM).flatMap fun M =>
          (partsList (oddGeB w) sU sU sU).flatMap fun U =>
            (partsList (oddLtB m) (n - w - sM - sU) (n - w - sM - sU) (n - w - sM - sU)).map fun L =>
              (U, M, L)
  else []

lemma length_markedAtAM (H A m n : Nat) :
    ((markedAtAM H A m n).length : Int) =
      shiftFPS (m + 2 * (A / 2))
        (mulFPS (shiftFPS (m * (H - 1 - A)) (subQ2 (boxFPS (H - 1 - A) (A / 2))))
          (mulFPS (partFPS (oddGeB (m + 2 * (A / 2)))) (partFPS (oddLtB m)))) n := by
  set d := A / 2
  set h := H - 1 - A
  set w := m + 2 * d
  rw [← midFPS_eq h m d]
  unfold markedAtAM shiftFPS
  dsimp only
  by_cases hwn : w ≤ n
  · have hwn' : m + 2 * (A / 2) ≤ n := hwn
    simp only [hwn, hwn', ↓reduceIte]
    unfold mulFPS partFPS
    dsimp only
    norm_cast
    rw [List.length_flatMap]
    rw [sum_range_eq_list_sum]
    congr 1
    apply List.map_congr_left
    intro sM hsM
    rw [List.length_flatMap]
    have hinner : ∀ sU, ((midList h m d sM).flatMap fun M =>
        (partsList (oddGeB w) sU sU sU).flatMap fun U =>
          (partsList (oddLtB m) (n - w - sM - sU) (n - w - sM - sU) (n - w - sM - sU)).map fun L =>
            (U, M, L)).length =
        (midList h m d sM).length * ((partsList (oddGeB w) sU sU sU).length *
          (partsList (oddLtB m) (n - w - sM - sU) (n - w - sM - sU) (n - w - sM - sU)).length) := by
      intro sU
      rw [List.length_flatMap]
      have h1 : ((midList h m d sM).map fun M =>
          ((partsList (oddGeB w) sU sU sU).flatMap fun U =>
            (partsList (oddLtB m) (n - w - sM - sU) (n - w - sM - sU) (n - w - sM - sU)).map fun L =>
              (U, M, L)).length) =
          (midList h m d sM).map (fun _ => (partsList (oddGeB w) sU sU sU).length *
            (partsList (oddLtB m) (n - w - sM - sU) (n - w - sM - sU) (n - w - sM - sU)).length) := by
        apply List.map_congr_left; intro M _
        rw [List.length_flatMap]
        have h2 : ((partsList (oddGeB w) sU sU sU).map fun U =>
            ((partsList (oddLtB m) (n - w - sM - sU) (n - w - sM - sU) (n - w - sM - sU)).map fun L =>
              (U, M, L)).length) =
            (partsList (oddGeB w) sU sU sU).map (fun _ =>
              (partsList (oddLtB m) (n - w - sM - sU) (n - w - sM - sU) (n - w - sM - sU)).length) := by
          apply List.map_congr_left; intro U _; exact List.length_map _
        rw [h2, list_sum_map_const]
      rw [h1, list_sum_map_const]
    have hmap : ((List.range (n - w - sM + 1)).map fun sU =>
        ((midList h m d sM).flatMap fun M =>
          (partsList (oddGeB w) sU sU sU).flatMap fun U =>
            (partsList (oddLtB m) (n - w - sM - sU) (n - w - sM - sU) (n - w - sM - sU)).map fun L =>
              (U, M, L)).length).sum =
        (midList h m d sM).length *
          ∑ sU ∈ Finset.range (n - w - sM + 1),
            (partsList (oddGeB w) sU sU sU).length *
              (partsList (oddLtB m) (n - w - sM - sU) (n - w - sM - sU) (n - w - sM - sU)).length := by
      have : ((List.range (n - w - sM + 1)).map fun sU =>
          ((midList h m d sM).flatMap fun M =>
            (partsList (oddGeB w) sU sU sU).flatMap fun U =>
              (partsList (oddLtB m) (n - w - sM - sU) (n - w - sM - sU) (n - w - sM - sU)).map fun L =>
                (U, M, L)).length) =
          (List.range (n - w - sM + 1)).map (fun sU =>
            (midList h m d sM).length * ((partsList (oddGeB w) sU sU sU).length *
              (partsList (oddLtB m) (n - w - sM - sU) (n - w - sM - sU) (n - w - sM - sU)).length)) := by
        apply List.map_congr_left; intro sU _; exact hinner sU
      rw [this, ← sum_range_eq_list_sum, Finset.mul_sum]
    exact hmap
  · simp [hwn, w, d]

lemma nodup_markedAtAM (H A m n : Nat) : (markedAtAM H A m n).Nodup := by
  unfold markedAtAM
  dsimp only
  split_ifs with hwn
  · refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro sM _
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro sU _
        refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
        · intro M _
          refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
          · intro U _
            exact (nodup_partsList _ _ _ _).map (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)
          · refine (nodup_partsList _ _ _ _).imp ?_
            intro U₁ U₂ hne x h1 h2
            simp only [List.mem_map] at h1 h2
            rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h3⟩
            exact hne (Prod.mk.inj h3).1.symm
        · refine (nodup_midList _ _ _ _).imp ?_
          intro M₁ M₂ hne x h1 h2
          simp only [List.mem_flatMap, List.mem_map] at h1 h2
          rcases h1 with ⟨_, _, _, _, rfl⟩; rcases h2 with ⟨_, _, _, _, h3⟩
          exact hne (Prod.mk.inj (Prod.mk.inj h3).2).1.symm
      · refine List.nodup_range.imp ?_
        intro sU₁ sU₂ hne x h1 h2
        simp only [List.mem_flatMap, List.mem_map] at h1 h2
        rcases h1 with ⟨_, _, U₁, hU₁, _, _, rfl⟩
        rcases h2 with ⟨_, _, U₂, hU₂, _, _, h3⟩
        have hEq := (Prod.mk.inj h3).1
        have hs1 := (mem_partsList_top.mp hU₁).2.2
        have hs2 := (mem_partsList_top.mp hU₂).2.2
        rw [hEq] at hs2; omega
    · refine List.nodup_range.imp ?_
      intro sM₁ sM₂ hne x h1 h2
      simp only [List.mem_flatMap, List.mem_map] at h1 h2
      rcases h1 with ⟨_, _, M₁, hM₁, _, _, _, _, rfl⟩
      rcases h2 with ⟨_, _, M₂, hM₂, _, _, _, _, h3⟩
      have hEq := (Prod.mk.inj (Prod.mk.inj h3).2).1
      -- Both M₁, M₂ come from midList with sums sM₁, sM₂
      have hsum_mid : ∀ sM M, M ∈ midList (H - 1 - A) m (A / 2) sM → M.sum = sM := by
        intro sM M hM
        unfold midList at hM
        split_ifs at hM with hc
        · simp only [List.mem_map, mem_boxGen] at hM
          rcases hM with ⟨xs, ⟨hlen, _, _, hsum⟩, rfl⟩
          have : (xs.map (fun x => m + 2 * x)).sum = m * xs.length + 2 * xs.sum := by
            clear * -
            induction xs with
            | nil => simp
            | cons x tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
          rw [this, hlen, hsum]; omega
        · simp at hM
      have hs1 := hsum_mid sM₁ M₁ hM₁
      have hs2 := hsum_mid sM₂ M₂ hM₂
      rw [hEq] at hs2; omega
  · simp

lemma mem_markedAtAM {H A m n : Nat} (hm_odd : m % 2 = 1)
    {t : List Nat × List Nat × List Nat} :
    t ∈ markedAtAM H A m n ↔
      t.1.Pairwise (· ≥ ·) ∧ (∀ a ∈ t.1, a % 2 = 1 ∧ m + 2 * (A / 2) ≤ a) ∧
      t.2.1.length = H - 1 - A ∧ t.2.1.Pairwise (· ≥ ·) ∧
        (∀ a ∈ t.2.1, a % 2 = 1 ∧ m ≤ a ∧ a ≤ m + 2 * (A / 2)) ∧
      t.2.2.Pairwise (· ≥ ·) ∧ (∀ a ∈ t.2.2, a % 2 = 1 ∧ a < m) ∧
      m + 2 * (A / 2) + t.1.sum + t.2.1.sum + t.2.2.sum = n := by
  rcases t with ⟨U, M, L⟩
  set d := A / 2
  set h := H - 1 - A
  set w := m + 2 * d
  unfold markedAtAM
  dsimp only
  split_ifs with hwn
  · simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq,
      mem_midList hm_odd, mem_partsList_top, oddGeB, oddLtB, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨sM, hsM, sU, hsU, M', hM', U', hU', L', hL', rfl, rfl, rfl⟩
      refine ⟨hU'.1, fun a ha => (hU'.2.1 a ha).2, hM'.1, hM'.2.1, hM'.2.2.1,
        hL'.1, fun a ha => (hL'.2.1 a ha).2, ?_⟩
      omega
    · rintro ⟨hUpw, hUall, hMlen, hMpw, hMall, hLpw, hLall, hsum⟩
      refine ⟨M.sum, by omega, U.sum, by omega, M, ⟨hMlen, hMpw, hMall, rfl⟩,
        U, ⟨hUpw, fun a ha => ⟨by have := (hUall a ha).1; omega, hUall a ha⟩, rfl⟩,
        L, ⟨hLpw, fun a ha => ⟨by have := (hLall a ha).1; omega, hLall a ha⟩, by omega⟩,
        rfl, rfl, rfl⟩
  · simp only [List.not_mem_nil, false_iff]
    rintro ⟨_, _, _, _, _, _, _, hsum⟩; omega

/-- Full marked-row decomposition list over `(A, t, (U, M, L))` with `A < H`, `m = m0 + 2t ≤ n`. -/
def markedDecomp (H n : Nat) : List (Nat × Nat × (List Nat × List Nat × List Nat)) :=
  (List.range H).flatMap fun A =>
    let m0 := if A % 2 = 0 then 1 else 3
    (List.range (n + 1)).flatMap fun t =>
      (markedAtAM H A (m0 + 2 * t) n).map fun u => (A, t, u)

lemma nodup_markedDecomp (H n : Nat) : (markedDecomp H n).Nodup := by
  unfold markedDecomp
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro A _
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro t _
      exact (nodup_markedAtAM H A _ n).map (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)
    · refine List.nodup_range.imp ?_
      intro t₁ t₂ hne x h1 h2
      simp only [List.mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h3⟩
      exact hne (Prod.mk.inj (Prod.mk.inj h3).2).1.symm
  · refine List.nodup_range.imp ?_
    intro A₁ A₂ hne x h1 h2
    simp only [List.mem_flatMap, List.mem_map] at h1 h2
    rcases h1 with ⟨_, _, _, _, rfl⟩; rcases h2 with ⟨_, _, _, _, h3⟩
    exact hne (Prod.mk.inj h3).1.symm

/-- Forward map from `(A, t, (U, M, L))` to a marked cell `(λ, (i, j))`. -/
def decompToMarked (x : Nat × Nat × (List Nat × List Nat × List Nat)) :
    List Nat × (Nat × Nat) :=
  let (A, t, U, M, L) := x
  let d := A / 2
  let m0 := if A % 2 = 0 then 1 else 3
  let m := m0 + 2 * t
  let w := m + 2 * d
  let j := w - A
  (U ++ w :: (M ++ L), (U.length + 1, j))

lemma b_eq_markedDecomp_length {H : Nat} (hH : 1 ≤ H) (n : Nat) :
    b H n = (markedDecomp H n).length := by
  rw [← length_marked]
  have hinj : ∀ x ∈ markedDecomp H n, ∀ y ∈ markedDecomp H n,
      decompToMarked x = decompToMarked y → x = y := by
    intro ⟨A₁, t₁, U₁, M₁, L₁⟩ hx ⟨A₂, t₂, U₂, M₂, L₂⟩ hy heq
    simp only [markedDecomp, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at hx hy
    rcases hx with ⟨A₁', hA₁, t₁', ht₁, u₁, hu₁, hEq1A, hEq1t, hEq1u⟩
    subst A₁'; subst t₁'; subst u₁
    rcases hy with ⟨A₂', hA₂, t₂', ht₂, u₂, hu₂, hEq2A, hEq2t, hEq2u⟩
    subst A₂'; subst t₂'; subst u₂
    have hm1_odd : ((if A₁ % 2 = 0 then 1 else 3) + 2 * t₁) % 2 = 1 := by split_ifs <;> omega
    have hm2_odd : ((if A₂ % 2 = 0 then 1 else 3) + 2 * t₂) % 2 = 1 := by split_ifs <;> omega
    rcases (mem_markedAtAM hm1_odd).mp hu₁ with ⟨_, hU1, hM1len, _, hM1, _, hL1, _⟩
    rcases (mem_markedAtAM hm2_odd).mp hu₂ with ⟨_, hU2, hM2len, _, hM2, _, hL2, _⟩
    unfold decompToMarked at heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hlist, hlenU, hj⟩
    have hUlen : U₁.length = U₂.length := by omega
    have hUeq : U₁ = U₂ := by
      have := congrArg (List.take U₁.length) hlist
      rw [List.take_left, hUlen, List.take_left] at this
      exact this
    have htail : ((if A₁ % 2 = 0 then 1 else 3) + 2 * t₁ + 2 * (A₁ / 2)) :: (M₁ ++ L₁) =
        ((if A₂ % 2 = 0 then 1 else 3) + 2 * t₂ + 2 * (A₂ / 2)) :: (M₂ ++ L₂) := by
      have := congrArg (List.drop U₁.length) hlist
      rw [List.drop_left, hUlen, List.drop_left] at this
      exact this
    have hw : (if A₁ % 2 = 0 then 1 else 3) + 2 * t₁ + 2 * (A₁ / 2) =
        (if A₂ % 2 = 0 then 1 else 3) + 2 * t₂ + 2 * (A₂ / 2) := (List.cons.inj htail).1
    have hML : M₁ ++ L₁ = M₂ ++ L₂ := (List.cons.inj htail).2
    have hA : A₁ = A₂ := by
      have h1 : A₁ ≤ (if A₁ % 2 = 0 then 1 else 3) + 2 * t₁ + 2 * (A₁ / 2) := by split_ifs <;> omega
      have h2 : A₂ ≤ (if A₂ % 2 = 0 then 1 else 3) + 2 * t₂ + 2 * (A₂ / 2) := by split_ifs <;> omega
      omega
    subst hA
    have ht : t₁ = t₂ := by split_ifs at hw <;> omega
    subst ht
    have hMeq : M₁ = M₂ := by
      have := congrArg (List.take M₁.length) hML
      rw [List.take_left, hM1len, ← hM2len, List.take_left] at this
      exact this
    have hLeq : L₁ = L₂ := by
      have := congrArg (List.drop M₁.length) hML
      rw [List.drop_left, hM1len, ← hM2len, List.drop_left] at this
      exact this
    subst hUeq; subst hMeq; subst hLeq; rfl
  have hmap_nd : ((markedDecomp H n).map decompToMarked).Nodup :=
    (List.nodup_map_iff_inj_on (nodup_markedDecomp H n)).mpr hinj
  rw [← List.length_map (f := decompToMarked)]
  refine nodup_length_eq_of_mem_iff (nodup_marked H n) hmap_nd fun z => ?_
  rcases z with ⟨l, i, j⟩
  rw [mem_marked, List.mem_map]
  constructor
  · rintro ⟨⟨hpw, hodd, hsum⟩, hcell, hhook⟩
    rcases mem_cells.mp hcell with ⟨hi1, hi2, hj1, hj2⟩
    set w := l.getD (i - 1) 0
    have hw_odd : w % 2 = 1 := by
      have hw_mem : w ∈ l := by unfold w; rw [getD_eq_getElem (by omega)]; exact List.getElem_mem _
      exact hodd w hw_mem
    set A := w - j
    have hconj := conj_eq_add_legCount hpw hi1 hi2 hj2
    have hleg : legCount (l.drop i) j = H - 1 - A := by
      unfold hook at hhook; rw [hconj] at hhook; omega
    have hA_lt : A < H := by unfold hook at hhook; rw [hconj] at hhook; omega
    set d := A / 2
    set m0 := if A % 2 = 0 then 1 else 3
    set m := w - 2 * d
    have hm_odd : m % 2 = 1 := by omega
    have hm_ge : m0 ≤ m := by
      have : j + A = w := by omega
      change (if A % 2 = 0 then 1 else 3) ≤ w - 2 * (A / 2)
      split_ifs <;> omega
    have hm_j : m = if j % 2 = 1 then j else j + 1 := by
      have hwj : w = j + A := by omega
      change w - 2 * (A / 2) = if j % 2 = 1 then j else j + 1
      split_ifs <;> omega
    set t := (m - m0) / 2
    have hm_eq : m0 + 2 * t = m := by
      change m0 + 2 * ((m - m0) / 2) = m
      have hm0_odd : m0 % 2 = 1 := by unfold m0; split_ifs <;> decide
      omega
    have hw_eq : m + 2 * d = w := by omega
    set U := l.take (i - 1)
    set rest := l.drop i
    set M := rest.filter (fun a => decide (j ≤ a))
    set L := rest.filter (fun a => decide (a < j))
    have hrest_pw : rest.Pairwise (· ≥ ·) := hpw.drop
    have hML_eq : M ++ L = rest := by
      suffices ∀ r : List Nat, r.Pairwise (· ≥ ·) →
          r.filter (fun a => decide (j ≤ a)) ++ r.filter (fun a => decide (a < j)) = r from
        this rest hrest_pw
      intro r hrpw
      induction r with
      | nil => simp
      | cons a tl ih =>
        rcases pairwise_ge_cons.mp hrpw with ⟨hle, hpw'⟩
        by_cases hja : j ≤ a
        · have hnot : ¬ a < j := by omega
          simp only [List.filter_cons, hja, hnot, decide_true, decide_false, Bool.false_eq_true,
            ↓reduceIte, List.cons_append]
          congr 1; exact ih hpw'
        · have hlt : a < j := by omega
          have hnil : tl.filter (fun b => decide (j ≤ b)) = [] :=
            List.filter_eq_nil_iff.mpr fun b hb => by
              have := hle b hb; simp; omega
          have hall : tl.filter (fun b => decide (b < j)) = tl :=
            List.filter_eq_self.mpr fun b hb => by
              have := hle b hb; simp; omega
          simp only [List.filter_cons, hja, hlt, decide_true, decide_false, Bool.false_eq_true,
            ↓reduceIte, hnil, hall, List.nil_append]
    have hl_eq : U ++ w :: (M ++ L) = l := by
      rw [hML_eq]
      have h1 := List.take_append_drop (i - 1) l
      have hd : l.drop (i - 1) = w :: l.drop i := by
        unfold w
        rw [List.drop_eq_getElem_cons (by omega), getD_eq_getElem (by omega),
          show i - 1 + 1 = i by omega]
      rw [← hd, h1]
    have hUlen : U.length = i - 1 := by rw [List.length_take]; omega
    have hUall : ∀ a ∈ U, a % 2 = 1 ∧ w ≤ a := fun a ha => by
      have hm := List.mem_of_mem_take ha
      refine ⟨hodd a hm, ?_⟩
      rw [List.mem_iff_getElem] at ha
      rcases ha with ⟨r, hr, rfl⟩
      unfold w
      rw [List.getElem_take, getD_eq_getElem (by omega)]
      have hlt : r < i - 1 := by rw [List.length_take] at hr; omega
      exact List.pairwise_iff_getElem.mp hpw r (i - 1) (by omega) (by omega) hlt
    have hMall : ∀ a ∈ M, a % 2 = 1 ∧ m ≤ a ∧ a ≤ w := fun a ha => by
      rcases List.mem_filter.mp ha with ⟨hm, hja⟩
      simp only [decide_eq_true_eq] at hja
      have hm' := List.mem_of_mem_drop hm
      have ha_odd := hodd a hm'
      refine ⟨ha_odd, by omega, ?_⟩
      rw [List.mem_iff_getElem] at hm
      rcases hm with ⟨r, hr, rfl⟩
      unfold w
      have hr' : i + r < l.length := by
        unfold rest at hr
        rw [List.length_drop] at hr
        omega
      rw [List.getElem_drop, getD_eq_getElem (by omega)]
      exact List.pairwise_iff_getElem.mp hpw (i - 1) (i + r) (by omega) hr' (by omega)
    have hLall : ∀ a ∈ L, a % 2 = 1 ∧ a < m := fun a ha => by
      rcases List.mem_filter.mp ha with ⟨hm, hlt⟩
      simp only [decide_eq_true_eq] at hlt
      have hm' := List.mem_of_mem_drop hm
      exact ⟨hodd a hm', by omega⟩
    have hsum_parts : w + U.sum + M.sum + L.sum = n := by
      have := congrArg List.sum hl_eq
      simp only [List.sum_append, List.sum_cons] at this
      omega
    refine ⟨(A, t, U, M, L), ?_, ?_⟩
    · simp only [markedDecomp, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
      refine ⟨A, hA_lt, t, by omega, (U, M, L), ?_, rfl, rfl, rfl⟩
      have hm_odd' : (m0 + 2 * t) % 2 = 1 := by omega
      rw [mem_markedAtAM hm_odd']
      rw [hm_eq]
      exact ⟨hpw.take, fun a ha => by rw [hw_eq]; exact hUall a ha,
        hleg, hrest_pw.filter _, fun a ha => by rw [hw_eq]; exact hMall a ha,
        hrest_pw.filter _, hLall, by rw [hw_eq]; exact hsum_parts⟩
    · unfold decompToMarked
      dsimp only
      rw [show (if A % 2 = 0 then 1 else 3) + 2 * t = m from hm_eq, hw_eq, hl_eq, hUlen]
      simp only [Prod.mk.injEq]
      exact ⟨trivial, by omega, by omega⟩
  · rintro ⟨⟨A, t, U, M, L⟩, hmem, hdecomp⟩
    simp only [markedDecomp, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at hmem
    rcases hmem with ⟨A', hA', t', ht', u, hu, hEqA, hEqt, hEqu⟩
    subst A'; subst t'; subst u
    unfold decompToMarked at hdecomp
    dsimp only at hdecomp
    simp only [Prod.mk.injEq] at hdecomp
    rcases hdecomp with ⟨rfl, rfl, rfl⟩
    set d := A / 2
    set m0 := if A % 2 = 0 then 1 else 3
    set m := m0 + 2 * t
    set w := m + 2 * d
    set j := w - A
    have hm_odd : m % 2 = 1 := by unfold m m0; split_ifs <;> omega
    rcases (mem_markedAtAM hm_odd).mp hu with ⟨hUpw, hUall, hMlen, hMpw, hMall, hLpw, hLall, hsum⟩
    dsimp only at hUpw hUall hMlen hMpw hMall hLpw hLall hsum
    have hj_ge1 : 1 ≤ j := by unfold j w m m0 d; split_ifs <;> omega
    have hj_le_m : j ≤ m := by unfold j w m m0 d; split_ifs <;> omega
    have hj_gt_lt : ∀ a, a % 2 = 1 → (j ≤ a ↔ m ≤ a) := fun a ha => by
      unfold j w m m0 d; split_ifs <;> omega
    have hpw_ML : (M ++ L).Pairwise (· ≥ ·) := by
      rw [List.pairwise_append]
      exact ⟨hMpw, hLpw, fun a ha b hb => by have := (hMall a ha).2.1; have := (hLall b hb).2; omega⟩
    have hpw_wML : (w :: (M ++ L)).Pairwise (· ≥ ·) := by
      refine pairwise_ge_cons.mpr ⟨fun a ha => ?_, hpw_ML⟩
      rcases List.mem_append.mp ha with ha' | ha'
      · exact (hMall a ha').2.2
      · have := (hLall a ha').2; omega
    have hpw_all : (U ++ w :: (M ++ L)).Pairwise (· ≥ ·) := by
      rw [List.pairwise_append]
      refine ⟨hUpw, hpw_wML, fun a ha b hb => ?_⟩
      have haw := (hUall a ha).2
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact haw
      · rcases List.mem_append.mp hb' with hb'' | hb''
        · exact Nat.le_trans (hMall b hb'').2.2 haw
        · have := (hLall b hb'').2; omega
    have hodd_all : ∀ a ∈ U ++ w :: (M ++ L), a % 2 = 1 := fun a ha => by
      rcases List.mem_append.mp ha with ha1 | ha2
      · exact (hUall a ha1).1
      · rcases List.mem_cons.mp ha2 with rfl | ha3
        · omega
        · rcases List.mem_append.mp ha3 with ha4 | ha4
          · exact (hMall a ha4).1
          · exact (hLall a ha4).1
    have hsum_all : (U ++ w :: (M ++ L)).sum = n := by
      simp only [List.sum_append, List.sum_cons]; omega
    have hgetD : (U ++ w :: (M ++ L)).getD U.length 0 = w := by
      rw [getD_eq_getElem (by simp), List.getElem_append_right (le_refl _)]
      simp
    have hcell : (U.length + 1, j) ∈ cells (U ++ w :: (M ++ L)) := by
      rw [mem_cells]
      simp only [Nat.add_sub_cancel, hgetD]
      exact ⟨by omega, by simp, hj_ge1, by omega⟩
    have hdrop : (U ++ w :: (M ++ L)).drop (U.length + 1) = M ++ L := by
      have : U ++ w :: (M ++ L) = (U ++ [w]) ++ (M ++ L) := by simp
      rw [this, show U.length + 1 = (U ++ [w]).length by simp, List.drop_left]
    have hleg : legCount (M ++ L) j = M.length := by
      unfold legCount
      rw [List.filter_append, List.length_append]
      have hfM : M.filter (fun a => decide (j ≤ a)) = M :=
        List.filter_eq_self.mpr fun a ha => by
          have := hMall a ha
          simp [(hj_gt_lt a this.1).mpr this.2.1]
      have hfL : L.filter (fun a => decide (j ≤ a)) = [] :=
        List.filter_eq_nil_iff.mpr fun a ha => by
          have := hLall a ha
          simp only [decide_eq_true_eq]
          have := (hj_gt_lt a this.1).mp
          omega
      rw [hfM, hfL]; simp
    have hhook : hook (U ++ w :: (M ++ L)) (U.length + 1) j = H := by
      have hc := conj_eq_add_legCount hpw_all (i := U.length + 1) (j := j) (by omega) (by simp)
        (by simp only [Nat.add_sub_cancel, hgetD]; omega)
      unfold hook
      rw [hc, hdrop, hleg, hMlen, Nat.add_sub_cancel, hgetD]
      omega
    exact ⟨⟨hpw_all, hodd_all, hsum_all⟩, hcell, hhook⟩

/-- **Theorem (Eq. 7.1)**: for every `H ≥ 1` and `n : Nat`,
`b(H, n) = [q^n] P(q) * bRatioFPS H`. -/
theorem bFPS_eq {H : Nat} (hH : 1 ≤ H) (n : Nat) :
    (b H n : Int) = mulFPS oddPartsFPS (bRatioFPS H) n := by
  rw [b_eq_markedDecomp_length hH n]
  unfold markedDecomp
  rw [List.length_flatMap]
  have hsumA :
      (((List.range H).map fun A =>
        ((List.range (n + 1)).flatMap fun t =>
          (markedAtAM H A ((if A % 2 = 0 then 1 else 3) + 2 * t) n).map fun u => (A, t, u)).length).sum : Int) =
      ∑ A ∈ Finset.range H, ∑ t ∈ Finset.range (n + 1),
        ((markedAtAM H A ((if A % 2 = 0 then 1 else 3) + 2 * t) n).length : Int) := by
    rw [← sum_range_eq_list_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [List.length_flatMap, ← sum_range_eq_list_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [List.length_map]
  rw [hsumA]
  unfold bRatioFPS
  rw [mulFPS_finset_sum_right]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hA' : A < H := Finset.mem_range.mp hA
  set d := A / 2
  set h := H - 1 - A
  set m0 := if A % 2 = 0 then 1 else 3
  -- Rewrite each t-term via length_markedAtAM, oddGe_mul_oddLt, and prod_mul1Minus_odd
  have hterm : ∀ t ∈ Finset.range (n + 1),
      ((markedAtAM H A (m0 + 2 * t) n).length : Int) =
      ∑ r ∈ Finset.range (d + 1),
        mulFPS oddPartsFPS
          (scaleFPS ((-1 : Int) ^ r)
            (shiftFPS (2 * d + r * (r - 1) + (m0 + 2 * t) * (h + 1 + r))
              (subQ2 (mulFPS (boxFPS h d) (boxFPS r (d - r)))))) n := by
    intro t _
    set m := m0 + 2 * t
    have hm_odd : m % 2 = 1 := by unfold m m0; split_ifs <;> omega
    rw [length_markedAtAM, oddGe_mul_oddLt hm_odd]
    have hfold_mul : ∀ (L : List Nat) (f : FPS),
        L.foldr (fun i acc => mul1Minus (m + 2 * i) acc) f =
        mulFPS (L.foldr (fun i acc => mul1Minus (m + 2 * i) acc) oneFPS) f := by
      intro L f
      induction L with
      | nil => simp [mulFPS_one_left]
      | cons i rest ihr =>
        simp only [List.foldr_cons]
        rw [ihr, mul1Minus_mulFPS_left]
    rw [hfold_mul, prod_mul1Minus_odd m d]
    rw [mulFPS_comm (fun k => ∑ r ∈ Finset.range (d + 1), _) oddPartsFPS]
    rw [mulFPS_comm (shiftFPS (m * h) _) _, mulFPS_assoc, mulFPS_shift_right]
    rw [mulFPS_finset_sum_left]
    have hsh_in : shiftFPS (m * h)
        (fun k => ∑ r ∈ Finset.range (d + 1),
          mulFPS (scaleFPS ((-1 : Int) ^ r)
            (shiftFPS (r * m + r * (r - 1)) (subQ2 (boxFPS r (d - r)))))
            (subQ2 (boxFPS h d)) k) =
        fun k => ∑ r ∈ Finset.range (d + 1),
          shiftFPS (m * h)
            (mulFPS (scaleFPS ((-1 : Int) ^ r)
              (shiftFPS (r * m + r * (r - 1)) (subQ2 (boxFPS r (d - r)))))
              (subQ2 (boxFPS h d))) k := by
      funext k; unfold shiftFPS; split_ifs <;> simp
    rw [hsh_in, mulFPS_finset_sum_right]
    have hsh : shiftFPS (m + 2 * d)
        (fun k => ∑ r ∈ Finset.range (d + 1),
          mulFPS oddPartsFPS
            (shiftFPS (m * h)
              (mulFPS (scaleFPS ((-1 : Int) ^ r)
                  (shiftFPS (r * m + r * (r - 1)) (subQ2 (boxFPS r (d - r)))))
                (subQ2 (boxFPS h d)))) k) n =
        ∑ r ∈ Finset.range (d + 1),
          shiftFPS (m + 2 * d)
            (mulFPS oddPartsFPS
              (shiftFPS (m * h)
                (mulFPS (scaleFPS ((-1 : Int) ^ r)
                    (shiftFPS (r * m + r * (r - 1)) (subQ2 (boxFPS r (d - r)))))
                  (subQ2 (boxFPS h d))))) n := by
      unfold shiftFPS; split_ifs <;> simp
    rw [hsh]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mulFPS_scale_left, mulFPS_shift_left, shiftFPS_scale, shiftFPS_shiftFPS,
      mulFPS_scale_right, mulFPS_shift_right, ← shiftFPS_scale, shiftFPS_shiftFPS,
      ← subQ2_mulFPS, mulFPS_comm (boxFPS r (d - r)) (boxFPS h d)]
    have hexp : m + 2 * d + (m * h + (r * m + r * (r - 1))) =
        2 * d + r * (r - 1) + m * (h + 1 + r) := by ring
    rw [hexp, mulFPS_scale_right, mulFPS_shift_right, shiftFPS_scale]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  rw [mulFPS_finset_sum_right]
  refine Finset.sum_congr rfl fun r _ => ?_
  set E := h + 1 + r
  set baseShift := 2 * d + r * (r - 1) + m0 * E
  set g : FPS := scaleFPS ((-1 : Int) ^ r)
    (shiftFPS baseShift (subQ2 (mulFPS (boxFPS h d) (boxFPS r (d - r)))))
  have hE1 : 1 ≤ E := by omega
  have h2E1 : 1 ≤ 2 * E := by omega
  have hstep : ∀ t : Nat,
      scaleFPS ((-1 : Int) ^ r)
        (shiftFPS (2 * d + r * (r - 1) + (m0 + 2 * t) * E)
          (subQ2 (mulFPS (boxFPS h d) (boxFPS r (d - r))))) =
      shiftFPS (2 * E * t) g := by
    intro t
    unfold g
    rw [shiftFPS_scale, shiftFPS_shiftFPS]
    have hexp : 2 * E * t + baseShift = 2 * d + r * (r - 1) + (m0 + 2 * t) * E := by
      unfold baseShift; ring
    rw [hexp]
  have hsum_t : ∑ t ∈ Finset.range (n + 1),
      mulFPS oddPartsFPS
        (scaleFPS ((-1 : Int) ^ r)
          (shiftFPS (2 * d + r * (r - 1) + (m0 + 2 * t) * E)
            (subQ2 (mulFPS (boxFPS h d) (boxFPS r (d - r)))))) n =
      mulFPS oddPartsFPS (fun k => ∑ t ∈ Finset.range (n + 1), shiftFPS (2 * E * t) g k) n := by
    rw [mulFPS_finset_sum_right]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hstep t]
  rw [hsum_t]
  -- Show (∑ t ∈ range (n+1), shiftFPS (2*E*t) g) k = div1Minus (2*E) g k for all k ≤ n
  have hgeom : ∀ k ≤ n, (∑ t ∈ Finset.range (n + 1), shiftFPS (2 * E * t) g k) =
      div1Minus (2 * E) g k := by
    intro k hk
    unfold div1Minus mulFPS geomFPS shiftFPS
    have hR : ∑ i ∈ Finset.range (k + 1), (if 1 ≤ 2 * E ∧ 2 * E ∣ i then (1 : Int) else 0) * g (k - i) =
        ∑ i ∈ (Finset.range (k + 1)).filter (fun i => 2 * E ∣ i), g (k - i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [h2E1]
    rw [hR]
    have hL : ∑ t ∈ Finset.range (n + 1), (if 2 * E * t ≤ k then g (k - 2 * E * t) else 0) =
        ∑ t ∈ (Finset.range (n + 1)).filter (fun t => 2 * E * t ≤ k), g (k - 2 * E * t) := by
      rw [Finset.sum_filter]
    rw [hL]
    refine Finset.sum_bij (fun t _ => 2 * E * t) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
      exact ⟨by omega, ⟨t, rfl⟩⟩
    · intro t₁ _ t₂ _ heq; exact Nat.eq_of_mul_eq_mul_left (by omega) heq
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      rcases hi.2 with ⟨t, rfl⟩
      have ht_le : t ≤ n := by
        have : t ≤ 2 * E * t := Nat.le_mul_of_pos_left t (by omega)
        omega
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, rfl⟩
    · intro _ _; rfl
  unfold mulFPS
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  dsimp only
  rw [hgeom (n - i) (by omega)]
  rfl

end OddPartHooksQuZangConjectureFails.Series

