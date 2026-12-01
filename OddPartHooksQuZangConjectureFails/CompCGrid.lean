/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.SpecDefsAsymp
public import OddPartHooksQuZangConjectureFails.Series
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The exact finite identities of the asymptotic proof (Theorem `thm:compC-asymp`)

Pure-kernel proofs, over the frozen `Spec` definitions, of the finite identities behind the
asymptotic part of Theorem `thm:compC-asymp`:

- the beta-type binomial cancellation
  `Σ_{r ≤ d} (−1)^r C(h + d, d) C(d, r)/(h + 1 + r) = 1/(h + d + 1)`, by induction on `d`
  with Pascal's rule (`f(x, d + 1) = f(x, d) − f(x + 1, d)`);
- the vanishing `Σ_{r ≤ d} (−1)^r C(d, r) r^j = 0` for `j < d`, from Mathlib's iterated forward
  difference of a monomial;
- the even-grid collapse `Q^d G_{l,d}(Q) Σ_{v ≥ 0} Q^{(v+1)(l+1)} (Q^{v+1}; Q)_d
  = Σ_{m ≥ 1} Q^{m(l+d+1)}`, by induction on `d` generalizing `l`. With
  `S(l, d) = Σ_v Q^{(v+1)(l+1)} (Q^{v+1}; Q)_d` one has `S(l, d + 1) = S(l, d) − Q^d S(l + 1, d)`,
  and the Gaussian ratio relations `boxFPS_ratio_d`, `boxFPS_ratio_swap` close the step after
  cancelling the unit `1 − Q^{d+1}`. The algebra of the step runs in `PowerSeries ℤ` through the
  coefficient embedding `PowerSeries.mk`.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.CompCGrid

open OddPartHooksQuZangConjectureFails.Series
open Finset

/-! ## Bridges from the frozen `Spec` definitions -/

/-- The frozen `binom` is `Nat.choose`. -/
theorem binom_eq : ∀ n k : Nat, Spec.binom n k = n.choose k
  | _, 0 => by simp [Spec.binom]
  | 0, k + 1 => by simp [Spec.binom]
  | n + 1, k + 1 => by
    rw [Spec.binom, binom_eq n k, binom_eq n (k + 1), Nat.choose_succ_succ]

/-- The parity sign is `(−1)^r`. -/
theorem sign_eq {R : Type*} [Ring R] (r : Nat) :
    (if r % 2 = 0 then (1 : R) else -1) = (-1) ^ r := by
  rcases Nat.even_or_odd r with h | h
  · rw [h.neg_one_pow]
    simp [Nat.even_iff.mp h]
  · rw [h.neg_one_pow]
    simp [Nat.odd_iff.mp h]

/-- The frozen `boxGen` is the library `boxGen`. -/
theorem boxGen_eq : ∀ h d n : Nat, Spec.boxGen h d n = Series.boxGen h d n
  | 0, d, n => by simp [Spec.boxGen, Series.boxGen]
  | h + 1, d, n => by
    simp only [Spec.boxGen, Series.boxGen]
    congr 1
    funext a
    rw [boxGen_eq h a (n - a)]

/-- The frozen `boxCount` is the library `boxFPS`. -/
theorem boxCount_eq (h d : Nat) : Spec.boxCount h d = boxFPS h d := by
  funext n
  simp [Spec.boxCount, boxFPS, boxGen_eq]

/-- The frozen `conv` is the library `mulFPS`. -/
theorem conv_eq (f g : Nat → Int) (n : Nat) : Spec.conv f g n = mulFPS f g n := by
  unfold Spec.conv mulFPS
  rw [sum_range_eq_list_sum]

theorem qpoch_zero (a : Nat) : Spec.qpoch a 0 = oneFPS := rfl

theorem qpoch_succ (a d : Nat) :
    Spec.qpoch a (d + 1) = mul1Minus (a + d) (Spec.qpoch a d) := rfl

/-! ## The coefficient embedding into `PowerSeries ℤ` -/

theorem mk_mulFPS (f g : FPS) :
    PowerSeries.mk (mulFPS f g) = PowerSeries.mk f * PowerSeries.mk g := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (PowerSeries.mk f) * PowerSeries.coeff j (PowerSeries.mk g))]
  simp [mulFPS, PowerSeries.coeff_mk]

theorem mk_shiftFPS (s : Nat) (f : FPS) :
    PowerSeries.mk (shiftFPS s f) = PowerSeries.X ^ s * PowerSeries.mk f := by
  ext n
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  unfold shiftFPS
  split_ifs <;> simp [PowerSeries.coeff_mk]

theorem mk_subFPS (f g : FPS) :
    PowerSeries.mk (subFPS f g) = PowerSeries.mk f - PowerSeries.mk g := by
  ext n
  simp [subFPS, PowerSeries.coeff_mk]

theorem mk_oneFPS : PowerSeries.mk oneFPS = (1 : PowerSeries Int) := by
  ext n
  simp [oneFPS, PowerSeries.coeff_mk, PowerSeries.coeff_one]

theorem mul1Minus_eq_sub (a : Nat) (f : FPS) : mul1Minus a f = subFPS f (shiftFPS a f) := rfl

theorem mk_mul1Minus (a : Nat) (f : FPS) :
    PowerSeries.mk (mul1Minus a f) = (1 - PowerSeries.X ^ a) * PowerSeries.mk f := by
  rw [mul1Minus_eq_sub, mk_subFPS, mk_shiftFPS]
  ring

theorem mk_inj {f g : FPS} (h : PowerSeries.mk f = PowerSeries.mk g) : f = g := by
  funext n
  have := congrArg (PowerSeries.coeff n) h
  simpa [PowerSeries.coeff_mk] using this

theorem shiftFPS_sub (s : Nat) (f g : FPS) :
    shiftFPS s (subFPS f g) = subFPS (shiftFPS s f) (shiftFPS s g) := by
  funext n
  unfold shiftFPS subFPS
  by_cases h : s ≤ n <;> simp [h]

/-! ## Locally finite sums of power series -/

/-- A family `t v` whose coefficient `n` vanishes for `v > n`. -/
def Vanish (t : Nat → FPS) : Prop := ∀ v n, n < v → t v n = 0

/-- The locally finite sum `Σ_v t v`, coefficient by coefficient. -/
def lsum (t : Nat → FPS) : FPS := fun n => ∑ v ∈ range (n + 1), t v n

theorem lsum_range {t : Nat → FPS} (ht : Vanish t) {n N : Nat} (hN : n < N) :
    lsum t n = ∑ v ∈ range N, t v n := by
  unfold lsum
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) ?_
  intro v _ hv
  simp only [Finset.mem_range, not_lt] at hv
  exact ht v n (by omega)

theorem lsum_sub (t u : Nat → FPS) :
    lsum (fun v => subFPS (t v) (u v)) = subFPS (lsum t) (lsum u) := by
  funext n
  simp [lsum, subFPS, Finset.sum_sub_distrib]

theorem vanish_shift {t : Nat → FPS} (ht : Vanish t) (s : Nat) :
    Vanish (fun v => shiftFPS s (t v)) := by
  intro v n hn
  simp only [shiftFPS]
  split_ifs
  · exact ht v _ (by omega)
  · rfl

theorem vanish_mul {t : Nat → FPS} (ht : Vanish t) (F : FPS) :
    Vanish (fun v => mulFPS F (t v)) := by
  intro v n hn
  simp only [mulFPS]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [ht v (n - i) (by omega), mul_zero]

theorem lsum_shift {t : Nat → FPS} (ht : Vanish t) (s : Nat) :
    lsum (fun v => shiftFPS s (t v)) = shiftFPS s (lsum t) := by
  funext n
  by_cases hs : s ≤ n
  · simp only [lsum, shiftFPS, hs, ↓reduceIte]
    exact (lsum_range ht (by omega)).symm
  · simp [lsum, shiftFPS, hs]

theorem lsum_mul {t : Nat → FPS} (ht : Vanish t) (F : FPS) :
    lsum (fun v => mulFPS F (t v)) = mulFPS F (lsum t) := by
  funext n
  simp only [lsum, mulFPS]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  rw [← lsum, lsum_range ht (N := n + 1) (by omega), Finset.mul_sum]

theorem lsum_mul1Minus {t : Nat → FPS} (ht : Vanish t) (a : Nat) :
    lsum (fun v => mul1Minus a (t v)) = mul1Minus a (lsum t) := by
  rw [mul1Minus_eq_mulFPS, ← lsum_mul ht]
  congr 1
  funext v
  rw [mul1Minus_eq_mulFPS]

/-! ## The arm series `S(l, d)` and its recursion in `d` -/

/-- The summand `Q^{(v+1)(l+1)} (Q^{v+1}; Q)_d`. -/
def term (l d v : Nat) : FPS := shiftFPS ((v + 1) * (l + 1)) (Spec.qpoch (v + 1) d)

/-- `S(l, d) = Σ_{v ≥ 0} Q^{(v+1)(l+1)} (Q^{v+1}; Q)_d`. -/
def S (l d : Nat) : FPS := lsum (term l d)

theorem vanish_shift_family (l : Nat) (f : Nat → FPS) :
    Vanish (fun v => shiftFPS ((v + 1) * (l + 1)) (f v)) := by
  intro v n hn
  have hle : v + 1 ≤ (v + 1) * (l + 1) := Nat.le_mul_of_pos_right _ (by omega)
  simp only [shiftFPS]
  split_ifs with h
  · omega
  · rfl

theorem vanish_term (l d : Nat) : Vanish (term l d) :=
  vanish_shift_family l (fun v => Spec.qpoch (v + 1) d)

theorem term_succ (l d v : Nat) :
    term l (d + 1) v = subFPS (term l d v) (shiftFPS d (term (l + 1) d v)) := by
  simp only [term, qpoch_succ, mul1Minus_eq_sub, shiftFPS_sub, shiftFPS_shiftFPS]
  rw [show (v + 1) * (l + 1) + (v + 1 + d) = d + (v + 1) * (l + 1 + 1) by ring]

/-- `S(l, d + 1) = S(l, d) − Q^d S(l + 1, d)`. -/
theorem S_succ (l d : Nat) : S l (d + 1) = subFPS (S l d) (shiftFPS d (S (l + 1) d)) := by
  unfold S
  rw [← lsum_shift (vanish_term (l + 1) d), ← lsum_sub]
  congr 1
  funext v
  exact term_succ l d v

/-- `(1 − Q^{l+1}) S(l, 0) = Q^{l+1}`. -/
theorem S_zero (l : Nat) : mul1Minus (l + 1) (S l 0) = shiftFPS (l + 1) oneFPS := by
  unfold S
  rw [← lsum_mul1Minus (vanish_term l 0)]
  have hg := vanish_shift_family l (fun _ => oneFPS)
  have hstep : ∀ v, mul1Minus (l + 1) (term l 0 v) =
      subFPS (shiftFPS ((v + 1) * (l + 1)) oneFPS) (shiftFPS ((v + 1 + 1) * (l + 1)) oneFPS) := by
    intro v
    simp only [term, qpoch_zero, mul1Minus_eq_sub, shiftFPS_shiftFPS]
    rw [show l + 1 + (v + 1) * (l + 1) = (v + 1 + 1) * (l + 1) by ring]
  funext n
  simp only [lsum, hstep, subFPS]
  rw [Finset.sum_range_sub' (fun v => shiftFPS ((v + 1) * (l + 1)) oneFPS n) (n + 1)]
  have h2 : shiftFPS ((n + 1 + 1) * (l + 1)) oneFPS n = 0 := hg (n + 1) n (by omega)
  rw [h2, sub_zero, zero_add, one_mul]

/-! ## The collapse -/

/-- `T(l, d) = Q^d G_{l,d}(Q) S(l, d)`. -/
def T (l d : Nat) : FPS := shiftFPS d (mulFPS (boxFPS l d) (S l d))

/-- `(1 − Q^{l+d+1}) T(l, d) = Q^{l+d+1}`. -/
theorem T_main (d : Nat) : ∀ l : Nat,
    mul1Minus (l + d + 1) (T l d) = shiftFPS (l + d + 1) oneFPS := by
  induction d with
  | zero =>
    intro l
    simp only [T, boxFPS_zero_right, mulFPS_one_left, shiftFPS_zero, Nat.add_zero]
    exact S_zero l
  | succ d ih =>
    intro l
    have h0 := congrArg PowerSeries.mk (ih l)
    have h1 := congrArg PowerSeries.mk (ih (l + 1))
    have hS := congrArg PowerSeries.mk (S_succ l d)
    have hB0 := congrArg PowerSeries.mk (boxFPS_ratio_d l d)
    have hB1 := congrArg PowerSeries.mk (boxFPS_ratio_swap l d)
    suffices H : mul1Minus (d + 1) (mul1Minus (l + (d + 1) + 1) (T l (d + 1))) =
        mul1Minus (d + 1) (shiftFPS (l + (d + 1) + 1) oneFPS) by
      have := congrArg (div1Minus (d + 1)) H
      rwa [div1Minus_mul1Minus (by omega), div1Minus_mul1Minus (by omega)] at this
    apply mk_inj
    simp only [T, mk_mul1Minus, mk_shiftFPS, mk_mulFPS, mk_subFPS, mk_oneFPS] at h0 h1 hS hB0 hB1 ⊢
    generalize PowerSeries.mk (boxFPS l (d + 1)) = B' at *
    generalize PowerSeries.mk (boxFPS l d) = B0 at *
    generalize PowerSeries.mk (boxFPS (l + 1) d) = B1 at *
    generalize PowerSeries.mk (S l (d + 1)) = S' at *
    generalize PowerSeries.mk (S l d) = S0 at *
    generalize PowerSeries.mk (S (l + 1) d) = S1 at *
    generalize (PowerSeries.X : PowerSeries Int) = X at *
    linear_combination
      (1 - X ^ (l + (d + 1) + 1)) * X ^ (d + 1) * ((1 - X ^ (d + 1)) * B') * hS +
      (1 - X ^ (l + (d + 1) + 1)) * X ^ (d + 1) * S0 * hB0 +
      (1 - X ^ (l + (d + 1) + 1)) * X ^ (d + 1) * X ^ d * S1 * hB1 +
      (1 - X ^ (l + (d + 1) + 1)) * X * h0 -
      X ^ (d + 1) * (1 - X ^ (l + 1)) * h1

/-- `T(l, d) = Q^{l+d+1}/(1 − Q^{l+d+1})`. -/
theorem T_eq (l d : Nat) : T l d = shiftFPS (l + d + 1) (geomFPS (l + d + 1)) := by
  have := congrArg (div1Minus (l + d + 1)) (T_main d l)
  rwa [div1Minus_mul1Minus (by omega), div1Minus_shift, div1Minus, mulFPS_one_right] at this

/-- The arm sum is the coefficient of `T(l, d)`. -/
theorem gridArm_eq_T (l d n : Nat) : Spec.gridArm l d n = T l d n := by
  have hT : T l d = lsum (fun v => shiftFPS d (mulFPS (boxFPS l d) (term l d v))) := by
    rw [lsum_shift (vanish_mul (vanish_term l d) _), lsum_mul (vanish_term l d)]
    rfl
  rw [hT, Spec.gridArm, ← sum_range_eq_list_sum]
  unfold lsum
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [term, mulFPS_shift_right, shiftFPS_shiftFPS]
  unfold shiftFPS
  split_ifs with h
  · rw [conv_eq, boxCount_eq, Nat.sub_sub]
  · rfl

/-- **Even-grid collapse.** `[Q^n] Q^d G_{l,d}(Q) Σ_{v ≥ 0} Q^{(v+1)(l+1)} (Q^{v+1}; Q)_d`
equals `[Q^n] Q^{h'}/(1 − Q^{h'})` with `h' = l + d + 1`. -/
theorem grid_collapse (l d n : Nat) : Spec.gridArm l d n = Spec.gridRef l d n := by
  rw [gridArm_eq_T, T_eq]
  unfold shiftFPS geomFPS Spec.gridRef
  by_cases h1 : l + d + 1 ≤ n
  · have hdvd : l + d + 1 ∣ n - (l + d + 1) ↔ l + d + 1 ∣ n := by
      constructor
      · intro h
        have := Nat.dvd_add h (dvd_refl (l + d + 1))
        rwa [Nat.sub_add_cancel h1] at this
      · intro h
        exact Nat.dvd_sub h (dvd_refl _)
    have h2 : 1 ≤ l + d + 1 := by omega
    have h3 : 1 ≤ n := by omega
    simp only [h1, h2, h3, hdvd, Nat.dvd_iff_mod_eq_zero, true_and, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    rw [eq_comm, ite_eq_right_iff]
    rintro ⟨hn, hm⟩
    exact absurd (Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero hm)) h1

/-! ## The binomial cancellations -/

/-- Pascal's rule for alternating binomial sums:
`Σ_{r ≤ d+1} (−1)^r C(d+1, r) g(r) = Σ_{r ≤ d} (−1)^r C(d, r) g(r) − Σ_{r ≤ d} (−1)^r C(d, r) g(r+1)`. -/
theorem pascal_alt {R : Type*} [CommRing R] (g : Nat → R) (d : Nat) :
    ∑ r ∈ range (d + 1 + 1), (-1 : R) ^ r * ((d + 1).choose r : R) * g r =
      ∑ r ∈ range (d + 1), (-1 : R) ^ r * (d.choose r : R) * g r -
        ∑ r ∈ range (d + 1), (-1 : R) ^ r * (d.choose r : R) * g (r + 1) := by
  have e1 : ∑ r ∈ range (d + 1 + 1), (-1 : R) ^ r * (d.choose r : R) * g r =
      ∑ r ∈ range (d + 1), (-1 : R) ^ r * (d.choose r : R) * g r := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  have e2 := Finset.sum_range_succ' (fun r => (-1 : R) ^ r * (d.choose r : R) * g r) (d + 1)
  rw [Finset.sum_range_succ', ← e1, e2]
  have key : ∑ r ∈ range (d + 1), (-1 : R) ^ (r + 1) * ((d + 1).choose (r + 1) : R) * g (r + 1) =
      ∑ r ∈ range (d + 1), (-1 : R) ^ (r + 1) * (d.choose (r + 1) : R) * g (r + 1) -
        ∑ r ∈ range (d + 1), (-1 : R) ^ r * (d.choose r : R) * g (r + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  rw [key]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one]
  ring

/-- `Σ_{r ≤ d} (−1)^r C(d, r)/(x + 1 + r) = d! x!/(x + d + 1)!`. -/
theorem beta_fact (d : Nat) : ∀ x : Nat,
    ∑ r ∈ range (d + 1), (-1 : Rat) ^ r * (d.choose r : Rat) * (1 / ((x : Rat) + 1 + r)) =
      (d.factorial : Rat) * x.factorial / (x + d + 1).factorial := by
  induction d with
  | zero =>
    intro x
    rw [Finset.sum_range_one, Nat.add_zero, Nat.factorial_succ, Nat.choose_self,
      Nat.factorial_zero]
    push_cast
    have : ((x.factorial : Nat) : Rat) ≠ 0 := by positivity
    field_simp
    ring
  | succ d ih =>
    intro x
    rw [pascal_alt (fun r => 1 / ((x : Rat) + 1 + r)) d, ih x]
    have hx := ih (x + 1)
    have hcongr : ∑ r ∈ range (d + 1), (-1 : Rat) ^ r * (d.choose r : Rat) *
        (1 / ((x : Rat) + 1 + ((r + 1 : Nat) : Rat))) =
        ∑ r ∈ range (d + 1), (-1 : Rat) ^ r * (d.choose r : Rat) *
          (1 / (((x + 1 : Nat) : Rat) + 1 + r)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      push_cast
      ring_nf
    rw [hcongr, hx,
      show x + 1 + d + 1 = (x + d + 1) + 1 by omega,
      show x + (d + 1) + 1 = (x + d + 1) + 1 by omega,
      Nat.factorial_succ (x + d + 1), Nat.factorial_succ x, Nat.factorial_succ d]
    have : (((x + d + 1).factorial : Nat) : Rat) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- **Beta-type cancellation.**
`Σ_{r ≤ d} (−1)^r C(h + d, d) C(d, r)/(h + 1 + r) = 1/(h + d + 1)`. -/
theorem beta_sum (h d : Nat) :
    ((List.range (d + 1)).map (fun r => (if r % 2 = 0 then (1 : Rat) else -1) *
      ((Spec.binom (h + d) d : Nat) : Rat) * ((Spec.binom d r : Nat) : Rat) /
        ((h + 1 + r : Nat) : Rat))).sum =
      1 / ((h + d + 1 : Nat) : Rat) := by
  rw [← sum_range_eq_list_sum]
  have hterm : ∀ r ∈ range (d + 1), (if r % 2 = 0 then (1 : Rat) else -1) *
      ((Spec.binom (h + d) d : Nat) : Rat) * ((Spec.binom d r : Nat) : Rat) /
        ((h + 1 + r : Nat) : Rat) =
      ((h + d).choose d : Rat) * ((-1 : Rat) ^ r * (d.choose r : Rat) *
        (1 / ((h : Rat) + 1 + r))) := by
    intro r _
    rw [sign_eq, binom_eq, binom_eq]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, beta_fact d h]
  have hc := Nat.choose_mul_factorial_mul_factorial (show d ≤ h + d by omega)
  rw [show h + d - d = h by omega] at hc
  have hc' : ((h + d).choose d : Rat) * (d.factorial : Rat) * (h.factorial : Rat) =
      ((h + d).factorial : Rat) := by exact_mod_cast hc
  rw [Nat.factorial_succ (h + d)]
  have : (((h + d).factorial : Nat) : Rat) ≠ 0 := by positivity
  push_cast
  rw [← hc']
  have : ((d.factorial : Nat) : Rat) ≠ 0 := by positivity
  have : ((h.factorial : Nat) : Rat) ≠ 0 := by positivity
  have : ((h + d).choose d : Rat) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show d ≤ h + d by omega)).ne'
  field_simp

/-- **Finite differences kill low powers.** `Σ_{r ≤ d} (−1)^r C(d, r) r^j = 0` for `j < d`. -/
theorem alt_binom_pow (d j : Nat) (hj : j < d) :
    ((List.range (d + 1)).map (fun r => (if r % 2 = 0 then (1 : Int) else -1) *
      (Spec.binom d r : Int) * (r : Int) ^ j)).sum = 0 := by
  have key := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := Int) hj) 0
  rw [fwdDiff_iter_eq_sum_shift] at key
  simp only [smul_eq_mul, zero_add, nsmul_eq_mul, mul_one, Pi.zero_apply] at key
  rw [← sum_range_eq_list_sum]
  have hterm : ∀ r ∈ range (d + 1), (if r % 2 = 0 then (1 : Int) else -1) *
      (Spec.binom d r : Int) * (r : Int) ^ j =
      (-1 : Int) ^ d * ((-1 : Int) ^ (d - r) * (d.choose r : Int) * (r : Int) ^ j) := by
    intro r hr
    have hr' : r ≤ d := by simp only [Finset.mem_range] at hr; omega
    rw [sign_eq, binom_eq, show (-1 : Int) ^ d = (-1) ^ (d - r) * (-1) ^ r by
      rw [← pow_add, Nat.sub_add_cancel hr']]
    have hsq : ((-1 : Int) ^ (d - r)) * ((-1 : Int) ^ (d - r)) = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (-(-1 : Int) ^ r * (d.choose r : Int) * (r : Int) ^ j) * hsq
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, key, mul_zero]

end OddPartHooksQuZangConjectureFails.CompCGrid
