/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.CompCGrid
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex generating function of `R_H`, grid collapse, and minor-arc bound (`CompCAsympGrid`)

Evaluates the formal marked-row ratio `Spec.ratio H` as a complex analytic function
`RH_cplx H q` on the open unit disk `‖q‖ < 1`:
1. Finite Gaussian binomial polynomial `boxPoly h d Q = ∑_{n ≤ hd} boxCount h d n · Q^n`,
   its Pascal and ratio identities, `boxPoly h d 1 = (h + d).choose d`, `‖boxPoly h d Q‖ ≤ (h+d).choose d`
   for `‖Q‖ ≤ 1`, and the `q`-binomial theorem `∏_{i < d} (1 - u Q^i) = ∑_{r ≤ d} (-1)^r Q^{r(r-1)/2} G_{r,d-r}(Q) u^r`.
2. `HasSum (fun n => (Spec.ratio H n : ℂ) * q ^ n) (RH_cplx H q)` for `‖q‖ < 1`.
3. Complex even-grid collapse `Q^d G_{l,d}(Q) ∑_{v ≥ 0} Q^{(v+1)(l+1)} (Q^{v+1}; Q)_d = Q^{l+d+1}/(1 - Q^{l+d+1})`
   for `‖Q‖ < 1`.
4. Exact decomposition `RH_cplx H (exp (-z)) = refH H z + corrH H z` for `0 < z.re`,
   where `refH H z = ∑_{a < H} exp (-2 h'_a z) / (1 - exp (-2 h'_a z))` and `corrH H z` is the
   sum of the alternating difference arms `corrArm H a z`.
5. Uniform minor-arc bound `‖RH_cplx H q‖ ≤ 4 * 4^H / (1 - ‖q‖)` for `‖q‖ < 1`, hence
   `‖RH_cplx H (exp (-t + I * θ))‖ ≤ 8 * 4^H / t` for `0 < t ≤ 1`.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.CompCAsympGrid

open OddPartHooksQuZangConjectureFails
open OddPartHooksQuZangConjectureFails.Series
open Finset

/-! ## Section 1: Finite Gaussian binomial polynomial `boxPoly` and `q`-binomial theorem -/

lemma boxCount_eq_zero_of_gt (h d n : Nat) (hn : h * d < n) : Spec.boxCount h d n = 0 := by
  rw [CompCGrid.boxCount_eq]
  unfold boxFPS
  have hnil : Series.boxGen h d n = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro xs hxs
    rcases mem_boxGen.mp hxs with ⟨hlen, _, hall, hsum⟩
    have hle : xs.sum ≤ xs.length * d := by
      have : ∀ l : List Nat, (∀ x ∈ l, x ≤ d) → l.sum ≤ l.length * d := by
        intro l hl
        induction l with
        | nil => simp
        | cons x tl ih =>
          have hx := hl x (by simp)
          have htl := ih (fun y hy => hl y (List.mem_cons_of_mem x hy))
          simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
          omega
      exact this xs hall
    rw [hlen, hsum] at hle
    omega
  simp [hnil]

lemma boxCount_nonneg (h d n : Nat) : 0 ≤ Spec.boxCount h d n := by
  unfold Spec.boxCount
  exact Int.natCast_nonneg _

/-- Finite polynomial evaluation of the Gaussian binomial `G_{h,d}(Q) = [h + d choose d]_Q`. -/
def boxPoly (h d : Nat) (Q : ℂ) : ℂ :=
  ∑ n ∈ range (h * d + 1), (Spec.boxCount h d n : ℂ) * Q ^ n

lemma boxPoly_eq_sum_of_ge {h d N : Nat} (hN : h * d ≤ N) (Q : ℂ) :
    boxPoly h d Q = ∑ n ∈ range (N + 1), (Spec.boxCount h d n : ℂ) * Q ^ n := by
  unfold boxPoly
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) ?_
  intro n _ hn
  simp only [Finset.mem_range, not_lt] at hn
  rw [boxCount_eq_zero_of_gt h d n (by omega), Int.cast_zero, zero_mul]

lemma boxPoly_zero_left (d : Nat) (Q : ℂ) : boxPoly 0 d Q = 1 := by
  unfold boxPoly
  simp [Spec.boxCount, Spec.boxGen]

lemma boxPoly_zero_right (h : Nat) (Q : ℂ) : boxPoly h 0 Q = 1 := by
  unfold boxPoly
  simp only [Nat.mul_zero, zero_add, range_one, sum_singleton, pow_zero, mul_one]
  rw [CompCGrid.boxCount_eq, boxFPS_zero_right]
  simp [oneFPS]

lemma sum_shiftFPS_poly {f : FPS} {D s N : Nat} (hD : ∀ n, D < n → f n = 0)
    (hN : D + s ≤ N) (Q : ℂ) :
    ∑ n ∈ range (N + 1), (shiftFPS s f n : ℂ) * Q ^ n =
      Q ^ s * ∑ n ∈ range (D + 1), (f n : ℂ) * Q ^ n := by
  have hzero : ∀ n, D + s < n → shiftFPS s f n = 0 := by
    intro n hn
    unfold shiftFPS
    split_ifs with h
    · exact hD (n - s) (by omega)
    · rfl
  have h1 : ∑ n ∈ range (N + 1), (shiftFPS s f n : ℂ) * Q ^ n =
      ∑ n ∈ range (D + s + 1), (shiftFPS s f n : ℂ) * Q ^ n := by
    refine (Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) ?_).symm
    intro n _ hn
    simp only [Finset.mem_range, not_lt] at hn
    rw [hzero n (by omega), Int.cast_zero, zero_mul]
  rw [h1, show D + s + 1 = s + (D + 1) by omega, Finset.sum_range_add]
  have hlow : ∑ x ∈ range s, (shiftFPS s f x : ℂ) * Q ^ x = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_range] at hx
    unfold shiftFPS
    simp [show ¬ s ≤ x by omega]
  rw [hlow, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold shiftFPS
  simp only [show s ≤ s + x by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [pow_add]; ring

lemma sum_mul1Minus_poly {f : FPS} {D a N : Nat} (hD : ∀ n, D < n → f n = 0)
    (hN : D + a ≤ N) (Q : ℂ) :
    ∑ n ∈ range (N + 1), (mul1Minus a f n : ℂ) * Q ^ n =
      (1 - Q ^ a) * ∑ n ∈ range (D + 1), (f n : ℂ) * Q ^ n := by
  have hadd : ∀ n, (mul1Minus a f n : ℂ) * Q ^ n =
      (f n : ℂ) * Q ^ n - (shiftFPS a f n : ℂ) * Q ^ n := by
    intro n
    unfold mul1Minus shiftFPS
    split_ifs <;> push_cast <;> ring
  simp_rw [hadd, Finset.sum_sub_distrib]
  have h1 : ∑ n ∈ range (N + 1), (f n : ℂ) * Q ^ n = ∑ n ∈ range (D + 1), (f n : ℂ) * Q ^ n := by
    refine (Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) ?_).symm
    intro n _ hn
    simp only [Finset.mem_range, not_lt] at hn
    rw [hD n (by omega), Int.cast_zero, zero_mul]
  rw [h1, sum_shiftFPS_poly hD hN Q]
  ring

lemma boxPoly_pascal1 (h d : Nat) (Q : ℂ) :
    boxPoly (h + 1) (d + 1) Q = boxPoly (h + 1) d Q + Q ^ (d + 1) * boxPoly h (d + 1) Q := by
  set N := (h + 1) * (d + 1)
  have h1 : boxPoly (h + 1) (d + 1) Q = ∑ n ∈ range (N + 1), (boxFPS (h + 1) (d + 1) n : ℂ) * Q ^ n := by
    unfold boxPoly
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [CompCGrid.boxCount_eq]
  rw [h1, boxFPS_pascal1]
  have hsplit : ∀ n, (addFPS (boxFPS (h + 1) d) (shiftFPS (d + 1) (boxFPS h (d + 1))) n : ℂ) * Q ^ n =
      (boxFPS (h + 1) d n : ℂ) * Q ^ n + (shiftFPS (d + 1) (boxFPS h (d + 1)) n : ℂ) * Q ^ n := by
    intro n; unfold addFPS; push_cast; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hA : ∑ n ∈ range (N + 1), (boxFPS (h + 1) d n : ℂ) * Q ^ n = boxPoly (h + 1) d Q := by
    rw [boxPoly_eq_sum_of_ge (N := N) (by dsimp only [N]; nlinarith)]
    refine Finset.sum_congr rfl fun n _ => by rw [CompCGrid.boxCount_eq]
  have hB : ∑ n ∈ range (N + 1), (shiftFPS (d + 1) (boxFPS h (d + 1)) n : ℂ) * Q ^ n =
      Q ^ (d + 1) * boxPoly h (d + 1) Q := by
    have hD : ∀ n, h * (d + 1) < n → boxFPS h (d + 1) n = 0 := by
      intro n hn; rw [← CompCGrid.boxCount_eq]; exact boxCount_eq_zero_of_gt h (d + 1) n hn
    rw [sum_shiftFPS_poly hD (N := N) (by dsimp only [N]; nlinarith) Q]
    congr 1
    unfold boxPoly
    refine Finset.sum_congr rfl fun n _ => by rw [CompCGrid.boxCount_eq]
  rw [hA, hB]

lemma boxPoly_pascal2 (h d : Nat) (Q : ℂ) :
    boxPoly (h + 1) (d + 1) Q = boxPoly h (d + 1) Q + Q ^ (h + 1) * boxPoly (h + 1) d Q := by
  set N := (h + 1) * (d + 1)
  have h1 : boxPoly (h + 1) (d + 1) Q = ∑ n ∈ range (N + 1), (boxFPS (h + 1) (d + 1) n : ℂ) * Q ^ n := by
    unfold boxPoly
    refine Finset.sum_congr rfl fun n _ => by rw [CompCGrid.boxCount_eq]
  rw [h1, boxFPS_pascal2]
  have hsplit : ∀ n, (addFPS (boxFPS h (d + 1)) (shiftFPS (h + 1) (boxFPS (h + 1) d)) n : ℂ) * Q ^ n =
      (boxFPS h (d + 1) n : ℂ) * Q ^ n + (shiftFPS (h + 1) (boxFPS (h + 1) d) n : ℂ) * Q ^ n := by
    intro n; unfold addFPS; push_cast; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hA : ∑ n ∈ range (N + 1), (boxFPS h (d + 1) n : ℂ) * Q ^ n = boxPoly h (d + 1) Q := by
    rw [boxPoly_eq_sum_of_ge (N := N) (by dsimp only [N]; nlinarith)]
    refine Finset.sum_congr rfl fun n _ => by rw [CompCGrid.boxCount_eq]
  have hB : ∑ n ∈ range (N + 1), (shiftFPS (h + 1) (boxFPS (h + 1) d) n : ℂ) * Q ^ n =
      Q ^ (h + 1) * boxPoly (h + 1) d Q := by
    have hD : ∀ n, (h + 1) * d < n → boxFPS (h + 1) d n = 0 := by
      intro n hn; rw [← CompCGrid.boxCount_eq]; exact boxCount_eq_zero_of_gt (h + 1) d n hn
    rw [sum_shiftFPS_poly hD (N := N) (by dsimp only [N]; nlinarith) Q]
    congr 1
    unfold boxPoly
    refine Finset.sum_congr rfl fun n _ => by rw [CompCGrid.boxCount_eq]
  rw [hA, hB]

lemma boxPoly_ratio_swap (h d : Nat) (Q : ℂ) :
    (1 - Q ^ (h + 1)) * boxPoly (h + 1) d Q = (1 - Q ^ (d + 1)) * boxPoly h (d + 1) Q := by
  have h1 := boxPoly_pascal1 h d Q
  have h2 := boxPoly_pascal2 h d Q
  linear_combination h2 - h1

lemma boxPoly_ratio_d (h d : Nat) (Q : ℂ) :
    (1 - Q ^ (d + 1)) * boxPoly h (d + 1) Q = (1 - Q ^ (h + d + 1)) * boxPoly h d Q := by
  set N := h * (d + 1) + (d + 1) + h
  have hD1 : ∀ n, h * (d + 1) < n → boxFPS h (d + 1) n = 0 := by
    intro n hn; rw [← CompCGrid.boxCount_eq]; exact boxCount_eq_zero_of_gt h (d + 1) n hn
  have hD2 : ∀ n, h * d < n → boxFPS h d n = 0 := by
    intro n hn; rw [← CompCGrid.boxCount_eq]; exact boxCount_eq_zero_of_gt h d n hn
  have hL : (1 - Q ^ (d + 1)) * boxPoly h (d + 1) Q =
      ∑ n ∈ range (N + 1), (mul1Minus (d + 1) (boxFPS h (d + 1)) n : ℂ) * Q ^ n := by
    rw [sum_mul1Minus_poly hD1 (N := N) (by omega) Q]
    congr 1
    unfold boxPoly
    refine Finset.sum_congr rfl fun n _ => by rw [CompCGrid.boxCount_eq]
  have hR : (1 - Q ^ (h + d + 1)) * boxPoly h d Q =
      ∑ n ∈ range (N + 1), (mul1Minus (h + d + 1) (boxFPS h d) n : ℂ) * Q ^ n := by
    rw [sum_mul1Minus_poly hD2 (N := N) (by dsimp only [N]; nlinarith) Q]
    congr 1
    unfold boxPoly
    refine Finset.sum_congr rfl fun n _ => by rw [CompCGrid.boxCount_eq]
  rw [hL, hR, boxFPS_ratio_d]

lemma boxPoly_one : ∀ h d : Nat, boxPoly h d 1 = (((h + d).choose d : Nat) : ℂ)
  | 0, d => by simp [boxPoly_zero_left]
  | h + 1, 0 => by simp [boxPoly_zero_right]
  | h + 1, d + 1 => by
    rw [boxPoly_pascal1, one_pow, one_mul, boxPoly_one (h + 1) d, boxPoly_one h (d + 1)]
    have hch : (h + 1 + (d + 1)).choose (d + 1) = (h + 1 + d).choose d + (h + (d + 1)).choose (d + 1) := by
      rw [show h + 1 + (d + 1) = (h + d + 1) + 1 by omega,
        Nat.choose_succ_succ, show h + 1 + d = h + d + 1 by omega,
        show h + (d + 1) = h + d + 1 by omega]
    rw [hch]; push_cast; ring

lemma norm_boxPoly_le (h d : Nat) {Q : ℂ} (hQ : ‖Q‖ ≤ 1) :
    ‖boxPoly h d Q‖ ≤ ((h + d).choose d : ℝ) := by
  unfold boxPoly
  calc ‖∑ n ∈ range (h * d + 1), (Spec.boxCount h d n : ℂ) * Q ^ n‖
      ≤ ∑ n ∈ range (h * d + 1), ‖(Spec.boxCount h d n : ℂ) * Q ^ n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ range (h * d + 1), ((Spec.boxCount h d n : Int) : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul, Complex.norm_intCast, norm_pow]
        have hnn : (0 : ℝ) ≤ (Spec.boxCount h d n : ℝ) := by exact_mod_cast boxCount_nonneg h d n
        rw [abs_of_nonneg hnn]
        have hpow : ‖Q‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg Q) hQ
        nlinarith
    _ = ((h + d).choose d : ℝ) := by
        have h1 := boxPoly_one h d
        unfold boxPoly at h1
        have hre := congrArg Complex.re h1
        simp only [one_pow, mul_one, Complex.re_sum, Complex.intCast_re, Complex.natCast_re] at hre
        exact hre

/-- Finite `q`-binomial theorem: `∏_{i < d} (1 - u Q^i) = ∑_{r ≤ d} (-1)^r Q^{r(r-1)/2} G_{r,d-r}(Q) u^r`. -/
theorem qbinom_prod (d : Nat) (u Q : ℂ) :
    ∏ i ∈ range d, (1 - u * Q ^ i) =
      ∑ r ∈ range (d + 1), (-1 : ℂ) ^ r * Q ^ (r * (r - 1) / 2) * boxPoly r (d - r) Q * u ^ r := by
  induction d with
  | zero => simp [boxPoly_zero_left]
  | succ d ih =>
    rw [Finset.prod_range_succ, ih]
    -- Expand (∑_{r ≤ d} c_r u^r) * (1 - u * Q^d)
    rw [mul_sub, mul_one, Finset.sum_mul]
    -- Rewrite RHS by splitting r = d + 1 then r = 0
    conv_rhs =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have h0 : (-1 : ℂ) ^ 0 * Q ^ (0 * (0 - 1) / 2) * boxPoly 0 (d + 1 - 0) Q * u ^ 0 = 1 := by
      simp [boxPoly_zero_left]
    have hlast : (-1 : ℂ) ^ (d + 1) * Q ^ ((d + 1) * (d + 1 - 1) / 2) *
        boxPoly (d + 1) (d + 1 - (d + 1)) Q * u ^ (d + 1) =
        -((-1 : ℂ) ^ d * Q ^ (d * (d - 1) / 2) * boxPoly d (d - d) Q * u ^ d * (u * Q ^ d)) := by
      simp only [Nat.sub_self, boxPoly_zero_right, Nat.add_sub_cancel]
      have hexp : (d + 1) * d / 2 = d * (d - 1) / 2 + d := by
        cases d with
        | zero => simp
        | succ m =>
          have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
          rw [h1, Nat.add_sub_cancel, Nat.add_mul_div_left _ _ (by omega)]
      rw [hexp, pow_add, pow_succ, pow_succ]
      ring
    -- Split LHS first sum at r = 0
    conv_lhs =>
      arg 1
      rw [Finset.sum_range_succ']
    have hl0 : (-1 : ℂ) ^ 0 * Q ^ (0 * (0 - 1) / 2) * boxPoly 0 (d - 0) Q * u ^ 0 = 1 := by
      simp [boxPoly_zero_left]
    -- Split LHS second sum at r = d
    conv_lhs =>
      arg 2
      rw [Finset.sum_range_succ]
    rw [hl0, h0, hlast]
    -- Now match the middle sum over r ∈ range d (representing index r + 1)
    have hmid :
        (∑ r ∈ range d, (-1 : ℂ) ^ (r + 1) * Q ^ ((r + 1) * r / 2) * boxPoly (r + 1) (d - (r + 1)) Q * u ^ (r + 1)) -
        (∑ r ∈ range d, (-1 : ℂ) ^ r * Q ^ (r * (r - 1) / 2) * boxPoly r (d - r) Q * u ^ r * (u * Q ^ d)) =
        ∑ r ∈ range d, (-1 : ℂ) ^ (r + 1) * Q ^ ((r + 1) * r / 2) *
          boxPoly (r + 1) (d + 1 - (r + 1)) Q * u ^ (r + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      have hsub1 : d + 1 - (r + 1) = (d - (r + 1)) + 1 := by omega
      have hsub2 : d - r = (d - (r + 1)) + 1 := by omega
      rw [hsub1, hsub2, boxPoly_pascal1 r (d - (r + 1)) Q]
      have hexp : r * (r - 1) / 2 + d = (r + 1) * r / 2 + (d - (r + 1) + 1) := by
        have htri : (r + 1) * r / 2 = r * (r - 1) / 2 + r := by
          cases r with
          | zero => simp
          | succ m =>
            have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
            rw [h1, Nat.add_sub_cancel, Nat.add_mul_div_left _ _ (by omega)]
        omega
      have hpowQ : Q ^ (r * (r - 1) / 2) * Q ^ d = Q ^ ((r + 1) * r / 2) * Q ^ (d - (r + 1) + 1) := by
        rw [← pow_add, ← pow_add, hexp]
      calc (-1 : ℂ) ^ (r + 1) * Q ^ ((r + 1) * r / 2) * boxPoly (r + 1) (d - (r + 1)) Q * u ^ (r + 1) -
            (-1 : ℂ) ^ r * Q ^ (r * (r - 1) / 2) * boxPoly r (d - (r + 1) + 1) Q * u ^ r * (u * Q ^ d)
          = (-1 : ℂ) ^ (r + 1) * Q ^ ((r + 1) * r / 2) * boxPoly (r + 1) (d - (r + 1)) Q * u ^ (r + 1) +
            (-1 : ℂ) ^ (r + 1) * (Q ^ (r * (r - 1) / 2) * Q ^ d) * boxPoly r (d - (r + 1) + 1) Q * u ^ (r + 1) := by
            rw [pow_succ (-1 : ℂ) r, pow_succ u r]; ring
        _ = (-1 : ℂ) ^ (r + 1) * Q ^ ((r + 1) * r / 2) *
              (boxPoly (r + 1) (d - (r + 1)) Q + Q ^ (d - (r + 1) + 1) * boxPoly r (d - (r + 1) + 1) Q) *
              u ^ (r + 1) := by
            rw [hpowQ]; ring
    -- Finish by matching sums
    have hrhs_mid : ∀ r ∈ range d, (r + 1) * (r + 1 - 1) / 2 = (r + 1) * r / 2 := fun r _ => by
      simp
    have hlhs_mid : ∀ r ∈ range d, (r + 1) * (r + 1 - 1) / 2 = (r + 1) * r / 2 := hrhs_mid
    have hrewrite :
        ∑ r ∈ range d, (-1 : ℂ) ^ (r + 1) * Q ^ ((r + 1) * (r + 1 - 1) / 2) *
          boxPoly (r + 1) (d + 1 - (r + 1)) Q * u ^ (r + 1) =
        ∑ r ∈ range d, (-1 : ℂ) ^ (r + 1) * Q ^ ((r + 1) * r / 2) *
          boxPoly (r + 1) (d + 1 - (r + 1)) Q * u ^ (r + 1) :=
      Finset.sum_congr rfl fun r hr => by rw [hrhs_mid r hr]
    have hrewrite2 :
        ∑ r ∈ range d, (-1 : ℂ) ^ (r + 1) * Q ^ ((r + 1) * (r + 1 - 1) / 2) *
          boxPoly (r + 1) (d - (r + 1)) Q * u ^ (r + 1) =
        ∑ r ∈ range d, (-1 : ℂ) ^ (r + 1) * Q ^ ((r + 1) * r / 2) *
          boxPoly (r + 1) (d - (r + 1)) Q * u ^ (r + 1) :=
      Finset.sum_congr rfl fun r hr => by rw [hlhs_mid r hr]
    rw [hrewrite, hrewrite2]
    linear_combination hmid

/-! ## Section 2: Complex generating function `RH_cplx` of `Spec.ratio H` -/

/-- Closed-form complex generating function `R_H(q)` of `Spec.ratio H` on `‖q‖ < 1`. -/
noncomputable def RH_cplx (H : Nat) (q : ℂ) : ℂ :=
  ∑ a ∈ range H, ∑ r ∈ range (a / 2 + 1),
    let d := a / 2
    let h := H - 1 - a
    let E := h + 1 + r
    let m0 := if a % 2 = 0 then 1 else 3
    let off := 2 * d + r * (r - 1) + m0 * E
    (-1 : ℂ) ^ r * q ^ off * boxPoly h d (q ^ 2) * boxPoly r (d - r) (q ^ 2) / (1 - q ^ (2 * E))

lemma hasSum_divX_of_finSupport {a D : Nat} (ha : 1 ≤ a) {f : Nat → Int}
    (hD : ∀ n, D < n → f n = 0) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n => (Spec.divX a f n : ℂ) * q ^ n)
      ((∑ m ∈ range (D + 1), (f m : ℂ) * q ^ m) / (1 - q ^ a)) := by
  have hqa : ‖q ^ a‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  -- For each m ≤ D, the shifted geometric series ∑_{j ≥ 0} f(m) q^{m + j a} sums to f(m) q^m / (1 - q^a)
  have hterm : ∀ m ∈ range (D + 1),
      HasSum (fun n => (if m ≤ n ∧ (n - m) % a = 0 then (f m : ℂ) else 0) * q ^ n)
        ((f m : ℂ) * q ^ m / (1 - q ^ a)) := by
    intro m _
    have hgeom : HasSum (fun j : Nat => (f m : ℂ) * q ^ m * (q ^ a) ^ j)
        ((f m : ℂ) * q ^ m / (1 - q ^ a)) := by
      rw [div_eq_mul_inv]
      exact (hasSum_geometric_of_norm_lt_one hqa).mul_left ((f m : ℂ) * q ^ m)
    -- Reindex j ↦ m + j * a
    let emb : Nat → Nat := fun j => m + j * a
    have hemb : Function.Injective emb := by
      intro j1 j2 h
      dsimp only [emb] at h
      have : j1 * a = j2 * a := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    rw [← hemb.hasSum_iff]
    · convert hgeom using 1
      funext j
      simp only [Function.comp_apply, emb, Nat.le_add_right, Nat.add_sub_cancel_left,
        Nat.mul_mod_left, and_self, ↓reduceIte, pow_add, pow_mul]
      ring
    · intro n hn
      have hno : ¬ (m ≤ n ∧ (n - m) % a = 0) := by
        rintro ⟨hle, hmod⟩
        apply hn
        refine ⟨(n - m) / a, ?_⟩
        dsimp only [emb]
        have hdiv := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
        omega
      simp [hno]
  have hsum := hasSum_sum hterm
  simp_rw [div_eq_mul_inv] at hsum
  rw [← Finset.sum_mul, ← div_eq_mul_inv] at hsum
  refine hsum.congr_fun fun n => ?_
  rw [← Finset.sum_mul]
  congr 1
  -- Show (Spec.divX a f n : ℂ) = ∑ m ∈ range (D + 1), if m ≤ n ∧ (n - m) % a = 0 then f m else 0
  unfold Spec.divX
  rw [← sum_range_eq_list_sum]
  push_cast
  -- Both sums collect f(n - j*a) for j ≤ n / a with n - j*a ≤ D
  have h1 : ∑ j ∈ range (n / a + 1), (f (n - j * a) : ℂ) =
      ∑ j ∈ range (n / a + 1), if n - j * a ≤ D then (f (n - j * a) : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rfl
    · rw [hD _ (by omega), Int.cast_zero]
  rw [h1]
  refine Finset.sum_bij_ne_zero (fun j _ _ => n - j * a) ?_ ?_ ?_ ?_
  · intro j hj hne
    simp only [Finset.mem_range] at hj ⊢
    by_contra hlt
    push Not at hlt
    simp [show ¬ n - j * a ≤ D by omega] at hne
  · intro j1 hj1 _ j2 hj2 _ heq
    simp only [Finset.mem_range] at hj1 hj2
    have hle1 : j1 * a ≤ n := le_trans (Nat.mul_le_mul_right a (by omega)) (Nat.div_mul_le_self n a)
    have hle2 : j2 * a ≤ n := le_trans (Nat.mul_le_mul_right a (by omega)) (Nat.div_mul_le_self n a)
    have : j1 * a = j2 * a := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  · intro m hm hne
    simp only [Finset.mem_range] at hm
    by_cases hcond : m ≤ n ∧ (n - m) % a = 0
    · refine ⟨(n - m) / a, Finset.mem_range.mpr ?_, ?_, ?_⟩
      · have : (n - m) / a ≤ n / a := Nat.div_le_div_right (Nat.sub_le n m)
        omega
      · have hdiv : (n - m) / a * a = n - m := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hcond.2)
        have hsub : n - (n - m) / a * a = m := by omega
        rw [hsub]
        simpa [hcond, show m ≤ D by omega] using hne
      · have hdiv : (n - m) / a * a = n - m := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hcond.2)
        omega
    · simp [hcond] at hne
  · intro j hj hne
    simp only [Finset.mem_range] at hj
    have hle : j * a ≤ n := le_trans (Nat.mul_le_mul_right a (by omega)) (Nat.div_mul_le_self n a)
    have hDle : n - j * a ≤ D := by
      by_contra hgt; simp [hgt] at hne
    have hsub1 : n - j * a ≤ n := Nat.sub_le _ _
    have hsub2 : n - (n - j * a) = j * a := by omega
    simp [hDle, hsub1, hsub2, Nat.mul_mod_left]

lemma ratioNum_eq_zero_of_gt (H a r n : Nat)
    (hn : 2 * (a / 2) + r * (r - 1) + (if a % 2 = 0 then 1 else 3) * (H - 1 - a + 1 + r) +
      2 * ((H - 1 - a) * (a / 2) + r * (a / 2 - r)) < n) :
    Spec.ratioNum H a r n = 0 := by
  set off := 2 * (a / 2) + r * (r - 1) + (if a % 2 = 0 then 1 else 3) * (H - 1 - a + 1 + r)
  have hratio : Spec.ratioNum H a r n =
      if off ≤ n ∧ (n - off) % 2 = 0 then
        (if r % 2 = 0 then 1 else -1) *
          Spec.conv (Spec.boxCount (H - 1 - a) (a / 2)) (Spec.boxCount r (a / 2 - r)) ((n - off) / 2)
      else 0 := rfl
  rw [hratio]
  by_cases h : off ≤ n ∧ (n - off) % 2 = 0
  · simp only [h, and_self, ↓reduceIte]
    have hoff : off + 2 * ((H - 1 - a) * (a / 2) + r * (a / 2 - r)) < n := hn
    have hconv0 : Spec.conv (Spec.boxCount (H - 1 - a) (a / 2))
        (Spec.boxCount r (a / 2 - r)) ((n - off) / 2) = 0 := by
      unfold Spec.conv
      rw [← sum_range_eq_list_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      by_cases hi1 : (H - 1 - a) * (a / 2) < i
      · rw [boxCount_eq_zero_of_gt _ _ _ hi1, zero_mul]
      · have hi2 : r * (a / 2 - r) < (n - off) / 2 - i := by omega
        rw [boxCount_eq_zero_of_gt _ _ _ hi2, mul_zero]
    rw [hconv0, mul_zero]
  · simp only [h, ↓reduceIte]

lemma sum_ratioNum_poly (H a r : Nat) (q : ℂ) :
    let d := a / 2
    let h := H - 1 - a
    let E := h + 1 + r
    let m0 := if a % 2 = 0 then 1 else 3
    let off := 2 * d + r * (r - 1) + m0 * E
    let D := off + 2 * (h * d + r * (d - r))
    ∑ n ∈ range (D + 1), (Spec.ratioNum H a r n : ℂ) * q ^ n =
      (-1 : ℂ) ^ r * q ^ off * boxPoly h d (q ^ 2) * boxPoly r (d - r) (q ^ 2) := by
  intro d h E m0 off D
  set M := h * d + r * (d - r)
  have hratio : ∀ n, Spec.ratioNum H a r n =
      if off ≤ n ∧ (n - off) % 2 = 0 then
        (if r % 2 = 0 then 1 else -1) *
          Spec.conv (Spec.boxCount h d) (Spec.boxCount r (d - r)) ((n - off) / 2)
      else 0 := fun _ => rfl
  -- Reindex non-zero terms n = off + 2 * m for m ≤ M
  have h1 : ∑ n ∈ range (D + 1), (Spec.ratioNum H a r n : ℂ) * q ^ n =
      ∑ m ∈ range (M + 1), ((-1 : ℂ) ^ r *
        (Spec.conv (Spec.boxCount h d) (Spec.boxCount r (d - r)) m : ℂ)) * q ^ (off + 2 * m) := by
    refine Finset.sum_bij_ne_zero (fun n _ _ => (n - off) / 2) ?_ ?_ ?_ ?_
    · intro n hn hne
      simp only [Finset.mem_range] at hn ⊢
      omega
    · intro n1 _ hne1 n2 _ hne2 heq
      rw [hratio] at hne1 hne2
      have hc1 : off ≤ n1 ∧ (n1 - off) % 2 = 0 := by
        by_contra hc; simp only [hc, ↓reduceIte, Int.cast_zero, zero_mul] at hne1; exact hne1 rfl
      have hc2 : off ≤ n2 ∧ (n2 - off) % 2 = 0 := by
        by_contra hc; simp only [hc, ↓reduceIte, Int.cast_zero, zero_mul] at hne2; exact hne2 rfl
      omega
    · intro m hm hne
      simp only [Finset.mem_range] at hm
      refine ⟨off + 2 * m, Finset.mem_range.mpr (by omega), ?_, by omega⟩
      rw [hratio]
      have hcond : off ≤ off + 2 * m ∧ (off + 2 * m - off) % 2 = 0 := ⟨by omega, by omega⟩
      simp only [hcond, and_self, ↓reduceIte]
      rw [show (off + 2 * m - off) / 2 = m by omega]
      push_cast
      rw [CompCGrid.sign_eq r]
      exact hne
    · intro n _ hne
      rw [hratio] at hne ⊢
      have hc : off ≤ n ∧ (n - off) % 2 = 0 := by
        by_contra hc; simp only [hc, ↓reduceIte, Int.cast_zero, zero_mul] at hne; exact hne rfl
      simp only [hc, and_self, ↓reduceIte]
      push_cast
      rw [CompCGrid.sign_eq r, show off + 2 * ((n - off) / 2) = n by omega]
  rw [h1]
  -- Pull out (-1)^r * q^off and identify the Cauchy product of boxPoly h d (q^2) and boxPoly r (d-r) (q^2)
  have hfactor : ∀ m, ((-1 : ℂ) ^ r *
      (Spec.conv (Spec.boxCount h d) (Spec.boxCount r (d - r)) m : ℂ)) * q ^ (off + 2 * m) =
      ((-1 : ℂ) ^ r * q ^ off) *
        ((Spec.conv (Spec.boxCount h d) (Spec.boxCount r (d - r)) m : ℂ) * (q ^ 2) ^ m) := by
    intro m; rw [pow_add, pow_mul]; ring
  simp_rw [hfactor, ← Finset.mul_sum]
  rw [mul_assoc ((-1 : ℂ) ^ r * q ^ off)]
  congr 1
  -- Cauchy product of two finite polynomials
  unfold boxPoly
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  -- Evaluate LHS by expanding Spec.conv
  have hconv : ∀ m, (Spec.conv (Spec.boxCount h d) (Spec.boxCount r (d - r)) m : ℂ) * (q ^ 2) ^ m =
      ∑ i ∈ range (m + 1), ((Spec.boxCount h d i : ℂ) * (q ^ 2) ^ i) *
        ((Spec.boxCount r (d - r) (m - i) : ℂ) * (q ^ 2) ^ (m - i)) := by
    intro m
    unfold Spec.conv
    rw [← sum_range_eq_list_sum]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hpow : (q ^ 2) ^ m = (q ^ 2) ^ i * (q ^ 2) ^ (m - i) := by
      rw [← pow_add, show i + (m - i) = m by omega]
    rw [hpow]
    ring
  simp_rw [hconv]
  -- Match double sums over (m, i) with i ≤ m ≤ M and (i, j) with i ≤ h*d, j ≤ r*(d-r)
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun p _ _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨m, i⟩ hp hne
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    constructor
    · by_contra hgt; push Not at hgt
      rw [boxCount_eq_zero_of_gt h d i (by omega)] at hne; simp at hne
    · by_contra hgt; push Not at hgt
      rw [boxCount_eq_zero_of_gt r (d - r) (m - i) (by omega)] at hne; simp at hne
  · intro ⟨m1, i1⟩ hp1 _ ⟨m2, i2⟩ hp2 _ heq
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp1 hp2
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    have hm1 : i1 < m1 + 1 := hp1.2
    have hm2 : i2 < m2 + 1 := hp2.2
    have hi : i1 = i2 := heq.1
    have hsub : m1 - i1 = m2 - i2 := heq.2
    have hm : m1 = m2 := by omega
    subst hm; subst hi; rfl
  · intro ⟨i, j⟩ hp hne
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    refine ⟨⟨i + j, i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
      Finset.mem_range.mpr (by dsimp only; omega)⟩, ?_, by simp⟩
    simpa [Nat.add_sub_cancel_left] using hne
  · intro ⟨m, i⟩ _ _; rfl

/-- `RH_cplx H q` is the exact complex power series sum of `Spec.ratio H` on `‖q‖ < 1`. -/
theorem hasSum_ratio_cplx (H : Nat) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n => (Spec.ratio H n : ℂ) * q ^ n) (RH_cplx H q) := by
  unfold RH_cplx
  have hinner : ∀ a ∈ range H, ∀ r ∈ range (a / 2 + 1),
      HasSum (fun n => (Spec.divX (2 * (H - 1 - a + 1 + r)) (Spec.ratioNum H a r) n : ℂ) * q ^ n)
        (let d := a / 2; let h := H - 1 - a; let E := h + 1 + r;
         let m0 := if a % 2 = 0 then 1 else 3; let off := 2 * d + r * (r - 1) + m0 * E;
         (-1 : ℂ) ^ r * q ^ off * boxPoly h d (q ^ 2) * boxPoly r (d - r) (q ^ 2) /
           (1 - q ^ (2 * E))) := by
    intro a _ r _
    have hs := hasSum_divX_of_finSupport (a := 2 * (H - 1 - a + 1 + r))
      (D := 2 * (a / 2) + r * (r - 1) + (if a % 2 = 0 then 1 else 3) * (H - 1 - a + 1 + r) +
        2 * ((H - 1 - a) * (a / 2) + r * (a / 2 - r)))
      (by omega) (fun n hn => ratioNum_eq_zero_of_gt H a r n hn) hq
    rwa [sum_ratioNum_poly H a r q] at hs
  have hsum := hasSum_sum fun a ha => hasSum_sum (hinner a ha)
  refine hsum.congr_fun fun n => ?_
  unfold Spec.ratio
  rw [← sum_range_eq_list_sum]
  have hinner_eq : ∀ a, ((List.range (a / 2 + 1)).map (fun r =>
      Spec.divX (2 * (H - 1 - a + 1 + r)) (Spec.ratioNum H a r) n)).sum =
      ∑ r ∈ range (a / 2 + 1), Spec.divX (2 * (H - 1 - a + 1 + r)) (Spec.ratioNum H a r) n :=
    fun a => (sum_range_eq_list_sum _ _).symm
  simp_rw [hinner_eq]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]

/-! ## Section 3: Complex even-grid collapse and `RH_cplx = refH + corrH` -/

/-- Complex arm sum `S_cplx l d Q = ∑' v, Q^{(v+1)(l+1)} ∏_{i < d} (1 - Q^{v+1+i})`. -/
noncomputable def S_cplx (l d : Nat) (Q : ℂ) : ℂ :=
  ∑' v : Nat, Q ^ ((v + 1) * (l + 1)) * ∏ i ∈ range d, (1 - Q ^ (v + 1 + i))

lemma summable_S_term (l d : Nat) {Q : ℂ} (hQ : ‖Q‖ < 1) :
    Summable (fun v : Nat => Q ^ ((v + 1) * (l + 1)) * ∏ i ∈ range d, (1 - Q ^ (v + 1 + i))) := by
  have hbound : ∀ v : Nat,
      ‖Q ^ ((v + 1) * (l + 1)) * ∏ i ∈ range d, (1 - Q ^ (v + 1 + i))‖ ≤
        (2 : ℝ) ^ d * ‖Q‖ ^ v := by
    intro v
    rw [norm_mul, norm_pow, norm_prod]
    have hprod : ∏ i ∈ range d, ‖1 - Q ^ (v + 1 + i)‖ ≤ (2 : ℝ) ^ d := by
      calc ∏ i ∈ range d, ‖1 - Q ^ (v + 1 + i)‖
          ≤ ∏ _i ∈ range d, (2 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
            have hp : ‖Q ^ (v + 1 + i)‖ ≤ 1 := by
              rw [norm_pow]; exact pow_le_one₀ (norm_nonneg Q) (le_of_lt hQ)
            calc ‖1 - Q ^ (v + 1 + i)‖ ≤ ‖(1 : ℂ)‖ + ‖Q ^ (v + 1 + i)‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := by linarith [norm_one (α := ℂ), hp]
              _ = 2 := by norm_num
        _ = (2 : ℝ) ^ d := by simp
    have hpow : ‖Q‖ ^ ((v + 1) * (l + 1)) ≤ ‖Q‖ ^ v := by
      apply pow_le_pow_of_le_one (norm_nonneg Q) (le_of_lt hQ)
      nlinarith
    calc ‖Q‖ ^ ((v + 1) * (l + 1)) * ∏ i ∈ range d, ‖1 - Q ^ (v + 1 + i)‖
        ≤ ‖Q‖ ^ v * (2 : ℝ) ^ d :=
          mul_le_mul hpow hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) (pow_nonneg (norm_nonneg Q) v)
      _ = (2 : ℝ) ^ d * ‖Q‖ ^ v := mul_comm _ _
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg Q) hQ).mul_left ((2 : ℝ) ^ d)) hbound

lemma S_cplx_zero (l : Nat) {Q : ℂ} (hQ : ‖Q‖ < 1) :
    S_cplx l 0 Q = Q ^ (l + 1) / (1 - Q ^ (l + 1)) := by
  unfold S_cplx
  simp only [range_zero, prod_empty, mul_one]
  have hQl : ‖Q ^ (l + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
  have hg := (hasSum_geometric_of_norm_lt_one hQl).mul_left (Q ^ (l + 1))
  rw [← div_eq_mul_inv] at hg
  rw [← hg.tsum_eq]
  congr 1; funext v
  rw [← pow_mul, ← pow_add]
  congr 1; ring

lemma S_cplx_succ (l d : Nat) {Q : ℂ} (hQ : ‖Q‖ < 1) :
    S_cplx l (d + 1) Q = S_cplx l d Q - Q ^ d * S_cplx (l + 1) d Q := by
  unfold S_cplx
  rw [← tsum_mul_left, ← (summable_S_term l d hQ).tsum_sub ((summable_S_term (l + 1) d hQ).mul_left (Q ^ d))]
  congr 1; funext v
  rw [Finset.prod_range_succ, mul_sub, mul_one, mul_sub]
  congr 1
  have hexp : (v + 1) * (l + 1) + (v + 1 + d) = d + (v + 1) * (l + 1 + 1) := by ring
  calc Q ^ ((v + 1) * (l + 1)) * ((∏ i ∈ range d, (1 - Q ^ (v + 1 + i))) * Q ^ (v + 1 + d))
      = (Q ^ ((v + 1) * (l + 1)) * Q ^ (v + 1 + d)) * ∏ i ∈ range d, (1 - Q ^ (v + 1 + i)) := by ring
    _ = Q ^ (d + (v + 1) * (l + 1 + 1)) * ∏ i ∈ range d, (1 - Q ^ (v + 1 + i)) := by
        rw [← pow_add, hexp]
    _ = Q ^ d * (Q ^ ((v + 1) * (l + 1 + 1)) * ∏ i ∈ range d, (1 - Q ^ (v + 1 + i))) := by
        rw [pow_add]; ring

/-- Complex even-grid collapse: `Q^d G_{l,d}(Q) S(l, d, Q) = Q^{l+d+1} / (1 - Q^{l+d+1})`. -/
theorem grid_collapse_cplx (d : Nat) : ∀ (l : Nat) {Q : ℂ}, ‖Q‖ < 1 →
    Q ^ d * boxPoly l d Q * S_cplx l d Q = Q ^ (l + d + 1) / (1 - Q ^ (l + d + 1)) := by
  induction d with
  | zero =>
    intro l Q hQ
    simp only [pow_zero, one_mul, boxPoly_zero_right, Nat.add_zero]
    exact S_cplx_zero l hQ
  | succ d ih =>
    intro l Q hQ
    have hne : ∀ m : Nat, 1 ≤ m → (1 : ℂ) - Q ^ m ≠ 0 := by
      intro m hm heq
      have h1 : Q ^ m = 1 := sub_eq_zero.mp heq |>.symm
      have hnorm : ‖Q ^ m‖ = 1 := by rw [h1, norm_one]
      rw [norm_pow] at hnorm
      have hlt : ‖Q‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
      linarith
    have h0 := ih l hQ
    have h1 := ih (l + 1) hQ
    have hS := S_cplx_succ l d hQ
    have hRd := boxPoly_ratio_d l d Q
    have hRs := boxPoly_ratio_swap l d Q
    have hne1 : 1 - Q ^ (d + 1) ≠ 0 := hne (d + 1) (by omega)
    have hne2 : 1 - Q ^ (l + 1) ≠ 0 := hne (l + 1) (by omega)
    have hne3 : 1 - Q ^ (l + d + 1) ≠ 0 := hne (l + d + 1) (by omega)
    have hne4 : 1 - Q ^ (l + (d + 1) + 1) ≠ 0 := hne (l + (d + 1) + 1) (by omega)
    have hne4' : 1 - Q ^ (l + 1 + d + 1) ≠ 0 := hne (l + 1 + d + 1) (by omega)
    -- Multiply by (1 - Q^(d+1)) * (1 - Q^(l+d+1+1)) and use the exact polynomial identity
    have h0' : (1 - Q ^ (l + d + 1)) * (Q ^ d * boxPoly l d Q * S_cplx l d Q) = Q ^ (l + d + 1) := by
      rw [h0]; field_simp
    have h1' : (1 - Q ^ (l + 1 + d + 1)) * (Q ^ d * boxPoly (l + 1) d Q * S_cplx (l + 1) d Q) =
        Q ^ (l + 1 + d + 1) := by
      rw [h1]; field_simp
    rw [eq_div_iff hne4]
    apply mul_left_cancel₀ hne1
    have hexp1 : l + 1 + d + 1 = l + (d + 1) + 1 := by omega
    rw [hexp1] at h1'
    have hpow1 : Q ^ (l + (d + 1) + 1) = Q * Q ^ (l + d + 1) := by
      rw [show l + (d + 1) + 1 = 1 + (l + d + 1) by omega, pow_add, pow_one]
    have hpow2 : Q ^ (d + 1) = Q * Q ^ d := by
      rw [show d + 1 = 1 + d by omega, pow_add, pow_one]
    have hpow3 : Q ^ (l + (d + 1) + 1) = Q ^ (d + 1) * Q ^ (l + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hS]
    calc (1 - Q ^ (d + 1)) * (Q ^ (d + 1) * boxPoly l (d + 1) Q *
            (S_cplx l d Q - Q ^ d * S_cplx (l + 1) d Q) * (1 - Q ^ (l + (d + 1) + 1)))
        = (1 - Q ^ (l + (d + 1) + 1)) * Q * ((1 - Q ^ (d + 1)) * boxPoly l (d + 1) Q) *
            (Q ^ d * S_cplx l d Q) -
          Q ^ (d + 1) * ((1 - Q ^ (d + 1)) * boxPoly l (d + 1) Q) *
            ((1 - Q ^ (l + (d + 1) + 1)) * (Q ^ d * S_cplx (l + 1) d Q)) := by
          rw [hpow2]; ring
      _ = (1 - Q ^ (l + (d + 1) + 1)) * Q *
            ((1 - Q ^ (l + d + 1)) * (Q ^ d * boxPoly l d Q * S_cplx l d Q)) -
          Q ^ (d + 1) * (1 - Q ^ (l + 1)) *
            ((1 - Q ^ (l + (d + 1) + 1)) * (Q ^ d * boxPoly (l + 1) d Q * S_cplx (l + 1) d Q)) := by
          conv_lhs => arg 1; rw [hRd]
          conv_lhs => arg 2; rw [← hRs]
          ring
      _ = (1 - Q ^ (l + (d + 1) + 1)) * Q * Q ^ (l + d + 1) -
          Q ^ (d + 1) * (1 - Q ^ (l + 1)) * Q ^ (l + (d + 1) + 1) := by
          rw [h0', h1']
      _ = (1 - Q ^ (d + 1)) * Q ^ (l + (d + 1) + 1) := by
          rw [mul_assoc (1 - Q ^ (l + (d + 1) + 1)), ← hpow1]
          linear_combination Q ^ (l + (d + 1) + 1) * (-hpow3)

/-- The Fermi-Dirac function `f(s) = (e^s + 1)⁻¹`. -/
noncomputable def fC (s : ℂ) : ℂ := (Complex.exp s + 1)⁻¹

/-- Iterated operator `corrOp d z g s = (∏_{i < d} (I - e^{-2iz} S_z)) g s`. -/
noncomputable def corrOp : Nat → ℂ → (ℂ → ℂ) → ℂ → ℂ
  | 0, _, g, s => g s
  | d + 1, z, g, s => corrOp d z g s - Complex.exp (-2 * (d : ℂ) * z) * corrOp d z g (s + z)

/-- Reference sum `refH H z = ∑_{a < H} e^{-2 h'_a z} / (1 - e^{-2 h'_a z})` with `h'_a = H - ⌈a/2⌉`. -/
noncomputable def refH (H : Nat) (z : ℂ) : ℂ :=
  ∑ a ∈ range H,
    let hp := H - (a + 1) / 2
    Complex.exp (-2 * (hp : ℂ) * z) / (1 - Complex.exp (-2 * (hp : ℂ) * z))

/-- Single correction arm `corrArm H a z`. -/
noncomputable def corrArm (H a : Nat) (z : ℂ) : ℂ :=
  let d := a / 2
  let l := H - 1 - a
  let Q := Complex.exp (-2 * z)
  let q := Complex.exp (-z)
  Q ^ d * boxPoly l d Q *
    (corrOp d z fC (((l + 1 : Nat) : ℂ) * z) -
      if a % 2 = 1 then q ^ (l + 1) * ∏ i ∈ range d, (1 - q * Q ^ i) else 0)

/-- Total correction `corrH H z = ∑_{a < H} corrArm H a z`. -/
noncomputable def corrH (H : Nat) (z : ℂ) : ℂ :=
  ∑ a ∈ range H, corrArm H a z

lemma norm_exp_neg_lt_one {s : ℂ} (hs : 0 < s.re) : ‖Complex.exp (-s)‖ < 1 := by
  rw [Complex.norm_exp, Complex.neg_re]
  exact Real.exp_lt_one_iff.mpr (by linarith)

lemma summable_alt_arm_norm (d : Nat) {z s : ℂ} (hz : 0 < z.re) (hs : 0 < s.re) :
    Summable (fun j : Nat => ‖(-1 : ℂ) ^ j * Complex.exp (-((j + 1 : Nat) : ℂ) * s) *
      ∏ i ∈ range d, (1 - Complex.exp (-2 * (i : ℂ) * z) * Complex.exp (-((j + 1 : Nat) : ℂ) * z))‖) := by
  have hlt : ‖Complex.exp (-s)‖ < 1 := norm_exp_neg_lt_one hs
  have hbound : ∀ j : Nat,
      ‖(-1 : ℂ) ^ j * Complex.exp (-((j + 1 : Nat) : ℂ) * s) *
        ∏ i ∈ range d, (1 - Complex.exp (-2 * (i : ℂ) * z) * Complex.exp (-((j + 1 : Nat) : ℂ) * z))‖ ≤
        (2 : ℝ) ^ d * ‖Complex.exp (-s)‖ ^ j := by
    intro j
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
    have hexp : ‖Complex.exp (-((j + 1 : Nat) : ℂ) * s)‖ ≤ ‖Complex.exp (-s)‖ ^ j := by
      have h1 : Complex.exp (-((j + 1 : Nat) : ℂ) * s) = Complex.exp (-s) ^ (j + 1) := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [h1, norm_pow]
      exact pow_le_pow_of_le_one (norm_nonneg _) (le_of_lt hlt) (by omega)
    have hprod : ∏ i ∈ range d,
        ‖1 - Complex.exp (-2 * (i : ℂ) * z) * Complex.exp (-((j + 1 : Nat) : ℂ) * z)‖ ≤ (2 : ℝ) ^ d := by
      calc ∏ i ∈ range d,
            ‖1 - Complex.exp (-2 * (i : ℂ) * z) * Complex.exp (-((j + 1 : Nat) : ℂ) * z)‖
          ≤ ∏ _i ∈ range d, (2 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
            have h1 : ‖Complex.exp (-2 * (i : ℂ) * z) * Complex.exp (-((j + 1 : Nat) : ℂ) * z)‖ ≤ 1 := by
              rw [← Complex.exp_add, Complex.norm_exp]
              apply Real.exp_le_one_iff.mpr
              have hre : (-2 * (i : ℂ) * z + -((j + 1 : Nat) : ℂ) * z).re =
                  -((2 * (i : ℝ) + ((j + 1 : Nat) : ℝ)) * z.re) := by
                have h2 : -2 * (i : ℂ) * z + -((j + 1 : Nat) : ℂ) * z =
                    -((2 * (i : ℝ) + ((j + 1 : Nat) : ℝ) : ℝ) : ℂ) * z := by push_cast; ring
                rw [h2, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
                  Complex.ofReal_im]
                ring
              rw [hre]
              nlinarith
            calc ‖1 - Complex.exp (-2 * (i : ℂ) * z) * Complex.exp (-((j + 1 : Nat) : ℂ) * z)‖
                ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-2 * (i : ℂ) * z) * Complex.exp (-((j + 1 : Nat) : ℂ) * z)‖ :=
                  norm_sub_le _ _
              _ ≤ 1 + 1 := by linarith [norm_one (α := ℂ), h1]
              _ = 2 := by norm_num
        _ = (2 : ℝ) ^ d := by simp
    calc ‖Complex.exp (-((j + 1 : Nat) : ℂ) * s)‖ *
          ∏ i ∈ range d, ‖1 - Complex.exp (-2 * (i : ℂ) * z) * Complex.exp (-((j + 1 : Nat) : ℂ) * z)‖
        ≤ ‖Complex.exp (-s)‖ ^ j * (2 : ℝ) ^ d :=
          mul_le_mul hexp hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) (pow_nonneg (norm_nonneg _) j)
      _ = (2 : ℝ) ^ d * ‖Complex.exp (-s)‖ ^ j := mul_comm _ _
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
    ((summable_geometric_of_lt_one (norm_nonneg _) hlt).mul_left ((2 : ℝ) ^ d))

lemma summable_alt_arm (d : Nat) {z s : ℂ} (hz : 0 < z.re) (hs : 0 < s.re) :
    Summable (fun j : Nat => (-1 : ℂ) ^ j * Complex.exp (-((j + 1 : Nat) : ℂ) * s) *
      ∏ i ∈ range d, (1 - Complex.exp (-2 * (i : ℂ) * z) * Complex.exp (-((j + 1 : Nat) : ℂ) * z))) :=
  Summable.of_norm (summable_alt_arm_norm d hz hs)

lemma tsum_alt_eq_corrOp (d : Nat) {z : ℂ} (hz : 0 < z.re) :
    ∀ {s : ℂ}, 0 < s.re →
      (∑' j : Nat, (-1 : ℂ) ^ j * Complex.exp (-((j + 1 : Nat) : ℂ) * s) *
        ∏ i ∈ range d, (1 - Complex.exp (-2 * (i : ℂ) * z) * Complex.exp (-((j + 1 : Nat) : ℂ) * z))) =
      corrOp d z fC s := by
  induction d with
  | zero =>
    intro s hs
    simp only [range_zero, prod_empty, mul_one, corrOp, fC]
    have hlt : ‖-Complex.exp (-s)‖ < 1 := by rw [norm_neg]; exact norm_exp_neg_lt_one hs
    have hg := (hasSum_geometric_of_norm_lt_one hlt).mul_left (Complex.exp (-s))
    have heq : Complex.exp (-s) * (1 - -Complex.exp (-s))⁻¹ = (Complex.exp s + 1)⁻¹ := by
      have hne1 : Complex.exp s + 1 ≠ 0 := by
        intro h
        have : Complex.exp s = -1 := eq_neg_of_add_eq_zero_left h
        have hnorm := congrArg norm this
        rw [Complex.norm_exp, norm_neg, norm_one] at hnorm
        have hgt : 1 < Real.exp s.re := Real.one_lt_exp_iff.mpr hs
        linarith
      have hne2 : 1 + Complex.exp (-s) ≠ 0 := by
        intro h
        have : Complex.exp (-s) = -1 := eq_neg_of_add_eq_zero_right h
        have hnorm := congrArg norm this
        rw [norm_neg, norm_one] at hnorm
        have hlt2 := norm_exp_neg_lt_one hs
        linarith
      rw [sub_neg_eq_add, ← div_eq_mul_inv, div_eq_iff hne2]
      apply mul_left_cancel₀ hne1
      rw [← mul_assoc, mul_inv_cancel₀ hne1, one_mul, add_mul, one_mul,
        ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [heq] at hg
    rw [← hg.tsum_eq]
    congr 1; funext j
    have h1 : Complex.exp (-((j + 1 : Nat) : ℂ) * s) = Complex.exp (-s) * Complex.exp (-s) ^ j := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, neg_pow]; ring
  | succ d ih =>
    intro s hs
    unfold corrOp
    rw [← ih hs, ← ih (show 0 < (s + z).re by simp only [Complex.add_re]; linarith)]
    rw [← tsum_mul_left,
      ← (summable_alt_arm d hz hs).tsum_sub
        ((summable_alt_arm d hz (by simp only [Complex.add_re]; linarith)).mul_left _)]
    congr 1; funext j
    rw [Finset.prod_range_succ, mul_sub, mul_one, mul_sub]
    congr 1
    have hexp : Complex.exp (-((j + 1 : Nat) : ℂ) * (s + z)) =
        Complex.exp (-((j + 1 : Nat) : ℂ) * s) * Complex.exp (-((j + 1 : Nat) : ℂ) * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring

lemma tsum_even_odd_sub {g : Nat → ℂ} (hg : Summable (fun j => ‖g j‖)) :
    (∑' m : Nat, g (2 * m)) - (∑' m : Nat, g (2 * m + 1)) = ∑' j : Nat, (-1 : ℂ) ^ j * g j := by
  have hev_norm : Summable (fun m : Nat => ‖g (2 * m)‖) :=
    hg.comp_injective (fun a b h => by omega)
  have hodd_norm : Summable (fun m : Nat => ‖g (2 * m + 1)‖) :=
    hg.comp_injective (fun a b h => by omega)
  have hev : Summable (fun m : Nat => g (2 * m)) := Summable.of_norm hev_norm
  have hodd : Summable (fun m : Nat => g (2 * m + 1)) := Summable.of_norm hodd_norm
  have hpair : HasSum (fun m : Nat => (-1 : ℂ) ^ (2 * m) * g (2 * m) + (-1 : ℂ) ^ (2 * m + 1) * g (2 * m + 1))
      ((∑' m, g (2 * m)) - (∑' m, g (2 * m + 1))) := by
    have h1 := hev.hasSum.sub hodd.hasSum
    refine h1.congr_fun fun m => ?_
    rw [pow_mul, neg_one_sq, one_pow, one_mul, pow_succ, pow_mul, neg_one_sq, one_pow]
    ring
  have halt : Summable (fun j : Nat => (-1 : ℂ) ^ j * g j) := by
    refine Summable.of_norm_bounded hg fun j => ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  -- Pair consecutive terms (2m, 2m+1) of ∑' j, (-1)^j * g j
  have hsum_pair : HasSum (fun m : Nat => (-1 : ℂ) ^ (2 * m) * g (2 * m) + (-1 : ℂ) ^ (2 * m + 1) * g (2 * m + 1))
      (∑' j : Nat, (-1 : ℂ) ^ j * g j) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have h2n : Filter.Tendsto (fun N : Nat => ∑ j ∈ range (2 * N), (-1 : ℂ) ^ j * g j)
          Filter.atTop (nhds (∑' j : Nat, (-1 : ℂ) ^ j * g j)) :=
        (halt.hasSum.tendsto_sum_nat).comp (Filter.tendsto_atTop_atTop_of_monotone
          (fun a b h => by omega) (fun b => ⟨b, by omega⟩))
      refine h2n.congr fun N => ?_
      induction N with
      | zero => simp
      | succ N ih =>
        rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, ih]
        ring
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (hev_norm.add hodd_norm)
      calc ‖(-1 : ℂ) ^ (2 * m) * g (2 * m) + (-1 : ℂ) ^ (2 * m + 1) * g (2 * m + 1)‖
          ≤ ‖(-1 : ℂ) ^ (2 * m) * g (2 * m)‖ + ‖(-1 : ℂ) ^ (2 * m + 1) * g (2 * m + 1)‖ :=
            norm_add_le _ _
        _ = ‖g (2 * m)‖ + ‖g (2 * m + 1)‖ := by
            simp [norm_pow]
  exact hpair.unique hsum_pair

/-- Exact decomposition `R_H(e^{-z}) = refH H z + corrH H z` for every `H` and `Re z > 0`. -/
theorem RH_cplx_eq_ref_add_corr (H : Nat) {z : ℂ} (hz : 0 < z.re) :
    RH_cplx H (Complex.exp (-z)) = refH H z + corrH H z := by
  unfold RH_cplx refH corrH
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  set d := a / 2
  set l := H - 1 - a
  set q := Complex.exp (-z)
  set Q := Complex.exp (-2 * z)
  have hQeq : Q = q ^ 2 := by
    unfold Q q
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hq : ‖q‖ < 1 := norm_exp_neg_lt_one hz
  have hQ : ‖Q‖ < 1 := by rw [hQeq, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hhp : H - (a + 1) / 2 = l + d + 1 := by omega
  have hQhp : Complex.exp (-2 * ((H - (a + 1) / 2 : Nat) : ℂ) * z) = Q ^ (l + d + 1) := by
    rw [hhp]; unfold Q; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  -- Expand each r-term geometric series and swap finite r-sum with infinite m-sum
  set m0 : Nat := if a % 2 = 0 then 1 else 3
  have hr_sum : ∀ r ∈ range (d + 1),
      HasSum (fun m : Nat =>
          (-1 : ℂ) ^ r * q ^ (2 * d + r * (r - 1) + m0 * (l + 1 + r)) *
            boxPoly l d (q ^ 2) * boxPoly r (d - r) (q ^ 2) * (q ^ (2 * (l + 1 + r))) ^ m)
        ((-1 : ℂ) ^ r * q ^ (2 * d + r * (r - 1) + m0 * (l + 1 + r)) *
          boxPoly l d (q ^ 2) * boxPoly r (d - r) (q ^ 2) / (1 - q ^ (2 * (l + 1 + r)))) := by
    intro r _
    have hqE : ‖q ^ (2 * (l + 1 + r))‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_norm_lt_one hqE).mul_left _
  have hswap := (hasSum_sum hr_sum).tsum_eq
  rw [← hswap]
  -- Simplify the inner r-sum at each m via qbinom_prod
  have hinner : ∀ m : Nat,
      (∑ r ∈ range (d + 1),
        (-1 : ℂ) ^ r * q ^ (2 * d + r * (r - 1) + m0 * (l + 1 + r)) *
          boxPoly l d (q ^ 2) * boxPoly r (d - r) (q ^ 2) * (q ^ (2 * (l + 1 + r))) ^ m) =
      Q ^ d * boxPoly l d Q *
        (q ^ ((2 * m + m0) * (l + 1)) * ∏ i ∈ range d, (1 - q ^ (2 * m + m0) * Q ^ i)) := by
    intro m
    rw [qbinom_prod d (q ^ (2 * m + m0)) Q, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hQeq]
    have h2 : 2 * (r * (r - 1) / 2) = r * (r - 1) := by
      rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have : (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by omega)]
      · have : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
          rw [Nat.add_sub_cancel]; ring
        rw [this, Nat.mul_div_cancel_left _ (by omega)]
    have hpow : q ^ (2 * d + r * (r - 1) + m0 * (l + 1 + r)) * (q ^ (2 * (l + 1 + r))) ^ m =
        (q ^ 2) ^ d * (q ^ ((2 * m + m0) * (l + 1)) *
          ((q ^ 2) ^ (r * (r - 1) / 2) * (q ^ (2 * m + m0)) ^ r)) := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      have : 2 * (r * (r - 1) / 2) = r * (r - 1) := h2
      have hlin : (2 * m + m0) * (l + 1) + (2 * (r * (r - 1) / 2) + (2 * m + m0) * r) =
          (2 * m + m0) * (l + 1 + r) + r * (r - 1) := by rw [this]; ring
      rw [hlin]; ring
    calc (-1 : ℂ) ^ r * q ^ (2 * d + r * (r - 1) + m0 * (l + 1 + r)) *
          boxPoly l d (q ^ 2) * boxPoly r (d - r) (q ^ 2) * (q ^ (2 * (l + 1 + r))) ^ m
        = (-1 : ℂ) ^ r * boxPoly l d (q ^ 2) * boxPoly r (d - r) (q ^ 2) *
            (q ^ (2 * d + r * (r - 1) + m0 * (l + 1 + r)) * (q ^ (2 * (l + 1 + r))) ^ m) := by ring
      _ = (q ^ 2) ^ d * boxPoly l d (q ^ 2) * (q ^ ((2 * m + m0) * (l + 1)) *
            ((-1 : ℂ) ^ r * (q ^ 2) ^ (r * (r - 1) / 2) * boxPoly r (d - r) (q ^ 2) *
              (q ^ (2 * m + m0)) ^ r)) := by rw [hpow]; ring
  simp_rw [hinner]
  rw [tsum_mul_left]
  -- Define g(j) = q^((j+1)*(l+1)) * ∏_{i < d} (1 - q^(j+1) * Q^i)
  let g : Nat → ℂ := fun j =>
    q ^ ((j + 1) * (l + 1)) * ∏ i ∈ range d, (1 - q ^ (j + 1) * Q ^ i)
  have hg_exp : ∀ j : Nat, g j =
      Complex.exp (-((j + 1 : Nat) : ℂ) * (((l + 1 : Nat) : ℂ) * z)) *
        ∏ i ∈ range d, (1 - Complex.exp (-2 * (i : ℂ) * z) * Complex.exp (-((j + 1 : Nat) : ℂ) * z)) := by
    intro j
    unfold g q Q
    congr 1
    · rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 1
      have h1 : Complex.exp (((j + 1 : Nat) : ℂ) * -z) = Complex.exp (-((j + 1 : Nat) : ℂ) * z) := by
        congr 1; ring
      have h2 : Complex.exp ((i : ℂ) * (-2 * z)) = Complex.exp (-2 * (i : ℂ) * z) := by
        congr 1; ring
      rw [h1, h2, mul_comm]
  have hspos : 0 < (((l + 1 : Nat) : ℂ) * z).re := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im]
    simp only [zero_mul, sub_zero]
    positivity
  have hg_norm : Summable (fun j => ‖g j‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) (summable_alt_arm_norm d hz hspos)
    rw [hg_exp j, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hg_sum : Summable g := Summable.of_norm hg_norm
  have hS_eq : S_cplx l d Q = ∑' m : Nat, g (2 * m + 1) := by
    unfold S_cplx
    congr 1; funext m
    unfold g
    rw [hQeq]
    have h1 : (q ^ 2) ^ ((m + 1) * (l + 1)) = q ^ ((2 * m + 1 + 1) * (l + 1)) := by
      rw [← pow_mul]; congr 1; ring
    rw [h1]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 2; ring
  have hgrid : Complex.exp (-2 * ((H - (a + 1) / 2 : Nat) : ℂ) * z) /
      (1 - Complex.exp (-2 * ((H - (a + 1) / 2 : Nat) : ℂ) * z)) =
      Q ^ d * boxPoly l d Q * ∑' m : Nat, g (2 * m + 1) := by
    rw [hQhp, ← grid_collapse_cplx d l hQ, hS_eq]
  have halt : (∑' m : Nat, g (2 * m)) - (∑' m : Nat, g (2 * m + 1)) =
      corrOp d z fC (((l + 1 : Nat) : ℂ) * z) := by
    rw [tsum_even_odd_sub hg_norm, ← tsum_alt_eq_corrOp d hz hspos]
    congr 1; funext j; rw [hg_exp j]; ring
  rw [hgrid]
  unfold corrArm
  dsimp only
  by_cases hae : a % 2 = 0
  · have hm0 : m0 = 1 := by simp [m0, hae]
    have hno : ¬ a % 2 = 1 := by omega
    simp only [hm0, hno, ↓reduceIte, sub_zero]
    have hlhs : (∑' m : Nat, q ^ ((2 * m + 1) * (l + 1)) * ∏ i ∈ range d, (1 - q ^ (2 * m + 1) * Q ^ i)) =
        ∑' m : Nat, g (2 * m) := rfl
    rw [hlhs, ← halt]
    ring
  · have hm0 : m0 = 3 := by simp [m0, hae]
    have ho : a % 2 = 1 := by omega
    simp only [hm0, ho, ↓reduceIte]
    have hev_sum : Summable (fun m : Nat => g (2 * m)) :=
      hg_sum.comp_injective (fun x y h => by omega)
    have hshift : (∑' m : Nat, q ^ ((2 * m + 3) * (l + 1)) * ∏ i ∈ range d, (1 - q ^ (2 * m + 3) * Q ^ i)) =
        (∑' m : Nat, g (2 * m)) - g 0 := by
      have h0 := hev_sum.tsum_eq_zero_add
      have h1 : (fun m : Nat => g (2 * (m + 1))) =
          fun m : Nat => q ^ ((2 * m + 3) * (l + 1)) * ∏ i ∈ range d, (1 - q ^ (2 * m + 3) * Q ^ i) := by
        funext m; unfold g; congr 1
      rw [h1] at h0
      linear_combination -h0
    have hg0 : g 0 = q ^ (l + 1) * ∏ i ∈ range d, (1 - q * Q ^ i) := by
      unfold g; simp
    rw [hshift, hg0, ← halt]
    ring

/-! ## Section 4: Uniform minor-arc bound on `RH_cplx` -/

lemma choose_le_two_pow (n k : Nat) : (n.choose k : ℝ) ≤ (2 : ℝ) ^ n := by
  have h : n.choose k ≤ 2 ^ n := by
    by_cases hk : k ≤ n
    · rw [← Nat.sum_range_choose n]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _
  exact_mod_cast h

/-- Crude uniform bound `‖RH_cplx H q‖ ≤ 4 * 4^H / (1 - ‖q‖)` for all `‖q‖ < 1`. -/
theorem norm_RH_cplx_le (H : Nat) {q : ℂ} (hq : ‖q‖ < 1) :
    ‖RH_cplx H q‖ ≤ 4 * (4 : ℝ) ^ H / (1 - ‖q‖) := by
  unfold RH_cplx
  have h1q : 0 < 1 - ‖q‖ := by linarith
  have hq2 : ‖q ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) (le_of_lt hq)
  calc ‖∑ a ∈ range H, ∑ r ∈ range (a / 2 + 1),
          (-1 : ℂ) ^ r * q ^ (2 * (a / 2) + r * (r - 1) +
            (if a % 2 = 0 then 1 else 3) * (H - 1 - a + 1 + r)) *
          boxPoly (H - 1 - a) (a / 2) (q ^ 2) * boxPoly r (a / 2 - r) (q ^ 2) /
          (1 - q ^ (2 * (H - 1 - a + 1 + r)))‖
      ≤ ∑ a ∈ range H, ∑ r ∈ range (a / 2 + 1),
          ‖(-1 : ℂ) ^ r * q ^ (2 * (a / 2) + r * (r - 1) +
            (if a % 2 = 0 then 1 else 3) * (H - 1 - a + 1 + r)) *
          boxPoly (H - 1 - a) (a / 2) (q ^ 2) * boxPoly r (a / 2 - r) (q ^ 2) /
          (1 - q ^ (2 * (H - 1 - a + 1 + r)))‖ := by
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ a ∈ range H, ∑ r ∈ range (a / 2 + 1),
          ((H - 1 - a + a / 2).choose (a / 2) : ℝ) * ((r + (a / 2 - r)).choose (a / 2 - r) : ℝ) / (1 - ‖q‖) := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun r hr => ?_
        rw [Finset.mem_range] at ha hr
        rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
        have hqp : ‖q‖ ^ (2 * (a / 2) + r * (r - 1) +
            (if a % 2 = 0 then 1 else 3) * (H - 1 - a + 1 + r)) ≤ 1 :=
          pow_le_one₀ (norm_nonneg q) (le_of_lt hq)
        have hb1 := norm_boxPoly_le (H - 1 - a) (a / 2) hq2
        have hb2 := norm_boxPoly_le r (a / 2 - r) hq2
        have hden : 1 - ‖q‖ ≤ ‖1 - q ^ (2 * (H - 1 - a + 1 + r))‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) (q ^ (2 * (H - 1 - a + 1 + r)))
          rw [norm_one, norm_pow] at htri
          have hp : ‖q‖ ^ (2 * (H - 1 - a + 1 + r)) ≤ ‖q‖ := by
            have h1 : 1 ≤ 2 * (H - 1 - a + 1 + r) := by omega
            calc ‖q‖ ^ (2 * (H - 1 - a + 1 + r)) ≤ ‖q‖ ^ 1 :=
                  pow_le_pow_of_le_one (norm_nonneg q) (le_of_lt hq) h1
              _ = ‖q‖ := pow_one _
          linarith
        have hnum : ‖q‖ ^ (2 * (a / 2) + r * (r - 1) +
              (if a % 2 = 0 then 1 else 3) * (H - 1 - a + 1 + r)) *
              ‖boxPoly (H - 1 - a) (a / 2) (q ^ 2)‖ * ‖boxPoly r (a / 2 - r) (q ^ 2)‖ ≤
            ((H - 1 - a + a / 2).choose (a / 2) : ℝ) * ((r + (a / 2 - r)).choose (a / 2 - r) : ℝ) := by
          have h1 : ‖q‖ ^ (2 * (a / 2) + r * (r - 1) +
              (if a % 2 = 0 then 1 else 3) * (H - 1 - a + 1 + r)) *
              ‖boxPoly (H - 1 - a) (a / 2) (q ^ 2)‖ ≤ ((H - 1 - a + a / 2).choose (a / 2) : ℝ) := by
            nlinarith [norm_nonneg (boxPoly (H - 1 - a) (a / 2) (q ^ 2))]
          nlinarith [norm_nonneg (boxPoly r (a / 2 - r) (q ^ 2))]
        exact div_le_div₀ (by positivity) hnum h1q hden
    _ ≤ 4 * (4 : ℝ) ^ H / (1 - ‖q‖) := by
        have hpull : (∑ a ∈ range H, ∑ r ∈ range (a / 2 + 1),
              ((H - 1 - a + a / 2).choose (a / 2) : ℝ) * ((r + (a / 2 - r)).choose (a / 2 - r) : ℝ) / (1 - ‖q‖)) =
            (∑ a ∈ range H, ∑ r ∈ range (a / 2 + 1),
              ((H - 1 - a + a / 2).choose (a / 2) : ℝ) * ((r + (a / 2 - r)).choose (a / 2 - r) : ℝ)) / (1 - ‖q‖) := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        rw [hpull]
        apply div_le_div_of_nonneg_right _ (le_of_lt h1q)
        calc ∑ a ∈ range H, ∑ r ∈ range (a / 2 + 1),
              ((H - 1 - a + a / 2).choose (a / 2) : ℝ) * ((r + (a / 2 - r)).choose (a / 2 - r) : ℝ)
            ≤ ∑ a ∈ range H, (2 : ℝ) ^ H * (2 : ℝ) ^ (a / 2) := by
              refine Finset.sum_le_sum fun a ha => ?_
              rw [Finset.mem_range] at ha
              rw [← Finset.mul_sum]
              have h1 : ((H - 1 - a + a / 2).choose (a / 2) : ℝ) ≤ (2 : ℝ) ^ H := by
                calc ((H - 1 - a + a / 2).choose (a / 2) : ℝ) ≤ (2 : ℝ) ^ (H - 1 - a + a / 2) :=
                      choose_le_two_pow _ _
                  _ ≤ (2 : ℝ) ^ H := pow_le_pow_right₀ (by norm_num) (by omega)
              have h2 : ∑ r ∈ range (a / 2 + 1), ((r + (a / 2 - r)).choose (a / 2 - r) : ℝ) =
                  (2 : ℝ) ^ (a / 2) := by
                have hnat : ∑ r ∈ range (a / 2 + 1), (r + (a / 2 - r)).choose (a / 2 - r) = 2 ^ (a / 2) := by
                  have hcongr : ∑ r ∈ range (a / 2 + 1), (r + (a / 2 - r)).choose (a / 2 - r) =
                      ∑ r ∈ range (a / 2 + 1), (a / 2).choose r := by
                    refine Finset.sum_congr rfl fun r hr => ?_
                    rw [Finset.mem_range] at hr
                    rw [show r + (a / 2 - r) = a / 2 by omega, Nat.choose_symm (by omega)]
                  rw [hcongr, Nat.sum_range_choose]
                exact_mod_cast hnat
              rw [h2]
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ ∑ _a ∈ range H, (2 : ℝ) ^ H * (2 : ℝ) ^ (H / 2) := by
              refine Finset.sum_le_sum fun a ha => ?_
              rw [Finset.mem_range] at ha
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
          _ ≤ 4 * (4 : ℝ) ^ H := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              have hH : (H : ℝ) ≤ (2 : ℝ) ^ H := by
                exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := H))
              have hpow : (2 : ℝ) ^ H * (2 : ℝ) ^ H = (4 : ℝ) ^ H := by
                rw [← mul_pow]; norm_num
              have hhalf : (2 : ℝ) ^ (H / 2) ≤ (2 : ℝ) ^ H :=
                pow_le_pow_right₀ (by norm_num) (Nat.div_le_self H 2)
              -- Actually H * 2^(H/2) ≤ 4 * 2^H for all H:
              -- Since 2^H * (H * 2^(H/2)) ≤ 2^H * (4 * 2^H) = 4 * 4^H!
              -- Check H ≤ 4 * 2^(H - H/2): let m = H - H/2, then H ≤ 2*m ≤ 4 * 2^m!
              have hHm : (H : ℝ) * (2 : ℝ) ^ (H / 2) ≤ 4 * (2 : ℝ) ^ H := by
                have hm : (H : ℝ) ≤ 4 * (2 : ℝ) ^ (H - H / 2) := by
                  have h1 : H ≤ 2 * (H - H / 2) := by omega
                  have h2 : H - H / 2 ≤ 2 ^ (H - H / 2) := Nat.le_of_lt Nat.lt_two_pow_self
                  have h3 : H ≤ 2 * 2 ^ (H - H / 2) := le_trans h1 (Nat.mul_le_mul_left 2 h2)
                  have h4 : (H : ℝ) ≤ 2 * (2 : ℝ) ^ (H - H / 2) := by exact_mod_cast h3
                  linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (H - H / 2) by positivity]
                have hadd : (2 : ℝ) ^ (H - H / 2) * (2 : ℝ) ^ (H / 2) = (2 : ℝ) ^ H := by
                  rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self H 2)]
                calc (H : ℝ) * (2 : ℝ) ^ (H / 2)
                    ≤ (4 * (2 : ℝ) ^ (H - H / 2)) * (2 : ℝ) ^ (H / 2) :=
                      mul_le_mul_of_nonneg_right hm (by positivity)
                  _ = 4 * (2 : ℝ) ^ H := by rw [mul_assoc, hadd]
              calc (H : ℝ) * ((2 : ℝ) ^ H * (2 : ℝ) ^ (H / 2))
                  = (2 : ℝ) ^ H * ((H : ℝ) * (2 : ℝ) ^ (H / 2)) := by ring
                _ ≤ (2 : ℝ) ^ H * (4 * (2 : ℝ) ^ H) :=
                    mul_le_mul_of_nonneg_left hHm (by positivity)
                _ = 4 * (4 : ℝ) ^ H := by rw [← hpow]; ring

lemma one_sub_exp_neg_ge_half {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t / 2 ≤ 1 - Real.exp (-t) := by
  -- exp(-t) ≤ 1 - t + t^2 / 2 ≤ 1 - t / 2 for 0 ≤ t ≤ 1
  -- Proof: exp(t) ≥ 1 + t, so exp(-t) ≤ 1/(1+t), and 1 - 1/(1+t) = t/(1+t) ≥ t/2!
  have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have h2 : Real.exp (-t) ≤ (1 + t)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) h1
  have h3 : t / 2 ≤ 1 - (1 + t)⁻¹ := by
    have h1t : 0 < 1 + t := by linarith
    rw [le_sub_iff_add_le]
    have h4 : (t / 2 + (1 + t)⁻¹) * (1 + t) ≤ 1 * (1 + t) := by
      field_simp
      nlinarith
    nlinarith
  linarith

theorem norm_RH_cplx_exp_le (H : Nat) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (θ : ℝ) :
    ‖RH_cplx H (Complex.exp (-(t : ℂ) + Complex.I * θ))‖ ≤ 8 * (4 : ℝ) ^ H / t := by
  set q := Complex.exp (-(t : ℂ) + Complex.I * θ)
  have hnorm : ‖q‖ = Real.exp (-t) := by
    unfold q
    rw [Complex.norm_exp]
    simp
  have hq : ‖q‖ < 1 := by rw [hnorm]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hbound := norm_RH_cplx_le H hq
  rw [hnorm] at hbound
  have hden := one_sub_exp_neg_ge_half ht0 ht1
  calc ‖RH_cplx H q‖ ≤ 4 * (4 : ℝ) ^ H / (1 - Real.exp (-t)) := hbound
    _ ≤ 4 * (4 : ℝ) ^ H / (t / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = 8 * (4 : ℝ) ^ H / t := by ring

end OddPartHooksQuZangConjectureFails.CompCAsympGrid
