/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.CompCAsympGF
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Saddle-point asymptotics for `q(n)`, `Q_1(n)`, `q(n) - q(n - 1)`, and `Err_k(n)` (`CompCAsympSaddle`)

Proves the four uniform saddle-point estimates at the saddle point `t = √(π² / (12 n))`
(parametrized by the eighth root `s := √(√(√t))`, so `t = s^8`, avoiding `Real.rpow` completely):
1. `qodd_asymp`: `|(Spec.qodd n : ℝ) - (1 / (2 * π * √2)) * √(π / A_0) * t^(3/2) * exp (2 * A_0 / t)| ≤ 200 * t^(5/2) * exp (2 * A_0 / t)`
   for `t ≤ 10^{-56}`, hence `(Spec.qodd n : ℝ) ≥ (1 / 32) * t^(3/2) * exp (2 * A_0 / t)`.
2. `Qsum_ratio_asymp`: `|(Spec.Qsum n : ℝ) / (Spec.qodd n : ℝ) - (1 / t + 1 / 2 + 3 / π²)| ≤ 10^6 * t^(1/2)`
   for `0 < t ≤ 10^{-56}`.
3. `qdiff_ratio_asymp`: `|((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ)) / (Spec.qodd n : ℝ) - t| ≤ 10^6 * t^2`
   for `0 < t ≤ 10^{-56}`.
4. `errK_div_qodd_bound`: given the marked-row convolution identities for `b(k, n)` and
   `b(k + 1, n)`, for odd `k ≥ 10^{30}` and every `n` with `0 < t = √(A_0 / n) ≤ 2 / k^2`
   (implied by `crossingY k n ≥ 1/2`, which is equivalent to `t ≤ 2 / (k * (k + 1))`),
   using the two-scale cutoff `θ_0 = max (300 * √k * s^12) (s^10)`:
   `‖Err_k(n)‖ / (Spec.qodd n : ℝ) ≤ 10^{22} / k^3`.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace OddPartHooksQuZangConjectureFails.CompCAsympSaddle

open OddPartHooksQuZangConjectureFails
open OddPartHooksQuZangConjectureFails.CompCAsympGrid
open OddPartHooksQuZangConjectureFails.CompCAsympRatio
open OddPartHooksQuZangConjectureFails.CompCAsympGF
open Filter MeasureTheory Topology

/-- The partition constant `A_0 = π² / 12`. -/
@[expose] noncomputable def A0 : ℝ := Real.pi ^ 2 / 12

lemma A0_gt : (3 / 4 : ℝ) < A0 := by
  unfold A0
  have hpi : (3.1 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  nlinarith

lemma A0_lt : A0 < 1 := by
  unfold A0
  have hpi : Real.pi < 3.2 := by linarith [Real.pi_lt_d2]
  nlinarith [Real.pi_pos]

lemma A0_pos : 0 < A0 := by linarith [A0_gt]

/-! ## Section 1: Elementary Gaussian moment identities and tail bounds on `[-L, L]` -/

/-- Odd continuous functions integrate to `0` on `[-L, L]`. -/
lemma integral_odd_symm {g : ℝ → ℂ} (hodd : ∀ x, g (-x) = -g x) (L : ℝ) :
    ∫ x in (-L)..L, g x = 0 := by
  have h1 : ∫ x in (-L)..L, g x = ∫ x in (-L)..L, g (-x) := by
    have := intervalIntegral.integral_comp_neg (f := g) (a := -L) (b := L)
    rw [neg_neg] at this
    exact this.symm
  have h2 : ∫ x in (-L)..L, g (-x) = -(∫ x in (-L)..L, g x) := by
    simp_rw [hodd]
    exact intervalIntegral.integral_neg
  have h3 : (∫ x in (-L)..L, g x) + (∫ x in (-L)..L, g x) = 0 := by
    calc (∫ x in (-L)..L, g x) + (∫ x in (-L)..L, g x)
        = (∫ x in (-L)..L, g x) + -(∫ x in (-L)..L, g x) := by rw [← h2, ← h1]
      _ = 0 := add_neg_cancel _
  have h4 : (2 : ℂ) * (∫ x in (-L)..L, g x) = 0 := by linear_combination h3
  exact (mul_eq_zero.mp h4).resolve_left (by norm_num)

/-- Even continuous functions satisfy `∫_{-L}^{L} g = 2 ∫_0^L g`. -/
lemma integral_even_symm {g : ℝ → ℝ} (heven : ∀ x, g (-x) = g x) (hg : Continuous g) (L : ℝ) :
    ∫ x in (-L)..L, g x = 2 * ∫ x in (0 : ℝ)..L, g x := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) (-L) 0) (hg.intervalIntegrable (μ := volume) 0 L)
  have hleft : ∫ x in (-L)..(0 : ℝ), g x = ∫ x in (0 : ℝ)..L, g x := by
    have := intervalIntegral.integral_comp_neg (f := g) (a := -L) (b := 0)
    simp only [neg_zero, neg_neg] at this
    rw [← this]
    exact intervalIntegral.integral_congr fun x _ => (heven x).symm
  linarith

/-- Gaussian upper tail on `(L, ∞)`: `∫ x in Ioi L, exp(-a x^2) ≤ exp(-a L^2) / (2 a L)`. -/
lemma integral_gaussian_tail_Ioi {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    ∫ x in Set.Ioi L, Real.exp (-a * x ^ 2) ≤ Real.exp (-a * L ^ 2) / (2 * a * L) := by
  have hint_g : IntegrableOn (fun x : ℝ => Real.exp (-a * x ^ 2)) (Set.Ioi L) volume :=
    (integrable_exp_neg_mul_sq ha).integrableOn
  let F : ℝ → ℝ := fun x => -Real.exp (-a * x ^ 2) / (2 * a * L)
  let f' : ℝ → ℝ := fun x => (x / L) * Real.exp (-a * x ^ 2)
  have hderiv : ∀ x ∈ Set.Ici L, HasDerivAt F (f' x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -a * t ^ 2) (-2 * a * x) x := by
      have h0 := ((hasDerivAt_pow 2 x).const_mul (-a))
      convert h0 using 1; rw [show (2 : Nat) - 1 = 1 by rfl]; push_cast; ring
    have h2 := (h1.exp.fun_neg).div_const (2 * a * L)
    convert h2 using 1
    unfold f'; field_simp
  have hlim : Tendsto F atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ => Real.exp (-a * x ^ 2)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg (neg_lt_zero.2 ha))
    have h1 := (h0.neg).div_const (2 * a * L)
    rw [neg_zero, zero_div] at h1
    exact h1
  have hint_f' : IntegrableOn f' (Set.Ioi L) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x hx => by
      have hx0 : 0 < x := lt_trans hL hx
      unfold f'; positivity) hlim
  have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_f' hlim
  have hle : ∀ x ∈ Set.Ioi L, Real.exp (-a * x ^ 2) ≤ f' x := by
    intro x hx
    unfold f'
    have h1 : 1 ≤ x / L := (one_le_div hL).mpr (le_of_lt hx)
    nlinarith [Real.exp_pos (-a * x ^ 2)]
  calc ∫ x in Set.Ioi L, Real.exp (-a * x ^ 2)
      ≤ ∫ x in Set.Ioi L, f' x := setIntegral_mono_on hint_g hint_f' measurableSet_Ioi hle
    _ = 0 - F L := heval
    _ = Real.exp (-a * L ^ 2) / (2 * a * L) := by unfold F; ring

/-- Truncated Gaussian integral on `[-L, L]` vs full Gaussian `√(π / a)`. -/
lemma abs_integral_gaussian_sub {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    |(∫ x in (-L)..L, Real.exp (-a * x ^ 2)) - Real.sqrt (Real.pi / a)| ≤
      Real.exp (-a * L ^ 2) / (a * L) := by
  have hfull := integral_gaussian a
  have hint := integrable_exp_neg_mul_sq ha
  -- Split ℝ = Iic (-L) ∪ Ioc (-L) L ∪ Ioi L
  have h1 : ∫ x : ℝ, Real.exp (-a * x ^ 2) =
      (∫ x in Set.Iic (-L), Real.exp (-a * x ^ 2)) +
      (∫ x in Set.Ioc (-L) L, Real.exp (-a * x ^ 2)) +
      (∫ x in Set.Ioi L, Real.exp (-a * x ^ 2)) := by
    have hun1 : Set.Iic (-L) ∪ Set.Ioc (-L) L = Set.Iic L := Set.Iic_union_Ioc_eq_Iic (by linarith)
    have hdisj1 : Disjoint (Set.Iic (-L)) (Set.Ioc (-L) L) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [Set.mem_Iic, Set.mem_Ioc] at hx1 hx2; linarith
    have hdisj2 : Disjoint (Set.Iic L) (Set.Ioi L) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [Set.mem_Iic, Set.mem_Ioi] at hx1 hx2; linarith
    have hun2 : Set.Iic L ∪ Set.Ioi L = Set.univ := Set.Iic_union_Ioi
    rw [← setIntegral_union hdisj1 measurableSet_Ioc hint.integrableOn hint.integrableOn, hun1,
      ← setIntegral_union hdisj2 measurableSet_Ioi hint.integrableOn hint.integrableOn, hun2,
      setIntegral_univ]
  have hneg_eq : ∫ x in Set.Iic (-L), Real.exp (-a * x ^ 2) = ∫ x in Set.Ioi L, Real.exp (-a * x ^ 2) := by
    rw [← integral_comp_neg_Ioi L (fun x : ℝ => Real.exp (-a * x ^ 2))]
    simp only [neg_sq]
  have hinterval : ∫ x in (-L)..L, Real.exp (-a * x ^ 2) = ∫ x in Set.Ioc (-L) L, Real.exp (-a * x ^ 2) :=
    intervalIntegral.integral_of_le (by linarith)
  have htail := integral_gaussian_tail_Ioi ha hL
  have htail_nn : 0 ≤ ∫ x in Set.Ioi L, Real.exp (-a * x ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ => le_of_lt (Real.exp_pos _)
  have hdiff : (∫ x in (-L)..L, Real.exp (-a * x ^ 2)) - Real.sqrt (Real.pi / a) =
      -(2 * ∫ x in Set.Ioi L, Real.exp (-a * x ^ 2)) := by
    linarith
  rw [hdiff, abs_neg, abs_of_nonneg (by linarith)]
  linarith [show 2 * (Real.exp (-a * L ^ 2) / (2 * a * L)) = Real.exp (-a * L ^ 2) / (a * L) by field_simp]

lemma integral_gaussian_symm_le {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) :
    ∫ x in (-L)..L, Real.exp (-a * x ^ 2) ≤ Real.sqrt (Real.pi / a) := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_gaussian a]
  exact setIntegral_le_integral (integrable_exp_neg_mul_sq ha) (Filter.Eventually.of_forall fun _ => le_of_lt (Real.exp_pos _))

/-- IBP recursion for even Gaussian moments on `[-L, L]`:
`∫_{-L}^L x^{2m+2} e^{-ax^2} dx = ((2m+1)/(2a)) ∫_{-L}^L x^{2m} e^{-ax^2} dx - L^{2m+1} e^{-aL^2} / a`. -/
lemma integral_gaussian_pow_even_succ (m : Nat) {a L : ℝ} (ha : 0 < a) :
    ∫ x in (-L)..L, x ^ (2 * m + 2) * Real.exp (-a * x ^ 2) =
      ((2 * (m : ℝ) + 1) / (2 * a)) * (∫ x in (-L)..L, x ^ (2 * m) * Real.exp (-a * x ^ 2)) -
        L ^ (2 * m + 1) * Real.exp (-a * L ^ 2) / a := by
  let u : ℝ → ℝ := fun x => x ^ (2 * m + 1)
  let u' : ℝ → ℝ := fun x => (2 * (m : ℝ) + 1) * x ^ (2 * m)
  let v : ℝ → ℝ := fun x => -Real.exp (-a * x ^ 2) / (2 * a)
  let v' : ℝ → ℝ := fun x => x * Real.exp (-a * x ^ 2)
  have hu : ∀ x ∈ Set.uIcc (-L) L, HasDerivAt u (u' x) x := by
    intro x _
    have h := hasDerivAt_pow (2 * m + 1) x
    convert h using 1
    unfold u'; simp only [Nat.add_sub_cancel]; push_cast; ring
  have hv : ∀ x ∈ Set.uIcc (-L) L, HasDerivAt v (v' x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -a * t ^ 2) (-2 * a * x) x := by
      have h0 := (hasDerivAt_pow 2 x).const_mul (-a)
      convert h0 using 1; rw [show (2 : Nat) - 1 = 1 by rfl]; push_cast; ring
    have h2 := (h1.exp.fun_neg).div_const (2 * a)
    convert h2 using 1
    unfold v'; field_simp
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    ((by unfold u'; fun_prop : Continuous u').intervalIntegrable (-L) L)
    ((by unfold v'; fun_prop : Continuous v').intervalIntegrable (-L) L)
  have hlhs : ∫ x in (-L)..L, x ^ (2 * m + 2) * Real.exp (-a * x ^ 2) = ∫ x in (-L)..L, u x * v' x := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    unfold u v'; rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ]; ring
  have hrhs_int : ∫ x in (-L)..L, u' x * v x =
      -((2 * (m : ℝ) + 1) / (2 * a)) * ∫ x in (-L)..L, x ^ (2 * m) * Real.exp (-a * x ^ 2) := by
    have hrew : ∀ x : ℝ, u' x * v x = (-((2 * (m : ℝ) + 1) / (2 * a))) * (x ^ (2 * m) * Real.exp (-a * x ^ 2)) := by
      intro x; unfold u' v; ring
    simp_rw [hrew, intervalIntegral.integral_const_mul]
  have hbdry : u L * v L - u (-L) * v (-L) = -(L ^ (2 * m + 1) * Real.exp (-a * L ^ 2) / a) := by
    unfold u v
    have hneg : (-L) ^ (2 * m + 1) = -(L ^ (2 * m + 1)) := by
      rw [Odd.neg_pow ⟨m, rfl⟩]
    rw [hneg, neg_sq]; ring
  rw [hlhs, hibp, hrhs_int, hbdry]
  ring

lemma integral_gaussian_sq_le {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) :
    ∫ x in (-L)..L, x ^ 2 * Real.exp (-a * x ^ 2) ≤ (1 / (2 * a)) * Real.sqrt (Real.pi / a) := by
  have h := integral_gaussian_pow_even_succ 0 ha (L := L)
  simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, one_mul, pow_one] at h
  have h0 := integral_gaussian_symm_le ha hL
  have hbdry : 0 ≤ L * Real.exp (-a * L ^ 2) / a := by positivity
  have hpos : 0 ≤ 1 / (2 * a) := by positivity
  nlinarith

lemma integral_gaussian_pow4_le {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) :
    ∫ x in (-L)..L, x ^ 4 * Real.exp (-a * x ^ 2) ≤ (3 / (4 * a ^ 2)) * Real.sqrt (Real.pi / a) := by
  have h := integral_gaussian_pow_even_succ 1 ha (L := L)
  simp only [Nat.cast_one, Nat.mul_one, Nat.reduceAdd] at h
  have h2 := integral_gaussian_sq_le ha hL
  have hbdry : 0 ≤ L ^ 3 * Real.exp (-a * L ^ 2) / a := by positivity
  have hmul : ((2 * 1 + 1) / (2 * a)) * (∫ x in (-L)..L, x ^ 2 * Real.exp (-a * x ^ 2)) ≤
      ((2 * 1 + 1) / (2 * a)) * ((1 / (2 * a)) * Real.sqrt (Real.pi / a)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have hident : ((2 * 1 + 1) / (2 * a)) * ((1 / (2 * a)) * Real.sqrt (Real.pi / a)) =
      (3 / (4 * a ^ 2)) * Real.sqrt (Real.pi / a) := by field_simp; ring
  linarith

lemma integral_gaussian_pow6_le {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) :
    ∫ x in (-L)..L, x ^ 6 * Real.exp (-a * x ^ 2) ≤ (15 / (8 * a ^ 3)) * Real.sqrt (Real.pi / a) := by
  have h := integral_gaussian_pow_even_succ 2 ha (L := L)
  simp only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] at h
  have h4 := integral_gaussian_pow4_le ha hL
  have hbdry : 0 ≤ L ^ 5 * Real.exp (-a * L ^ 2) / a := by positivity
  have hmul : ((2 * 2 + 1) / (2 * a)) * (∫ x in (-L)..L, x ^ 4 * Real.exp (-a * x ^ 2)) ≤
      ((2 * 2 + 1) / (2 * a)) * ((3 / (4 * a ^ 2)) * Real.sqrt (Real.pi / a)) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have hident : ((2 * 2 + 1) / (2 * a)) * ((3 / (4 * a ^ 2)) * Real.sqrt (Real.pi / a)) =
      (15 / (8 * a ^ 3)) * Real.sqrt (Real.pi / a) := by field_simp; ring
  linarith

/-- Odd absolute Gaussian moments on `[-L, L]`: `∫_{-L}^L |x|^{2m+1} e^{-a x^2} dx ≤ m! / a^{m+1}`. -/
lemma integral_gaussian_abs_odd_le (m : Nat) {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) :
    ∫ x in (-L)..L, |x| ^ (2 * m + 1) * Real.exp (-a * x ^ 2) ≤ (m.factorial : ℝ) / a ^ (m + 1) := by
  have heven : ∫ x in (-L)..L, |x| ^ (2 * m + 1) * Real.exp (-a * x ^ 2) =
      2 * ∫ x in (0 : ℝ)..L, x ^ (2 * m + 1) * Real.exp (-a * x ^ 2) := by
    have h1 := integral_even_symm (g := fun x : ℝ => |x| ^ (2 * m + 1) * Real.exp (-a * x ^ 2))
      (fun x => by rw [abs_neg, neg_sq]) (by fun_prop) L
    rw [h1]; congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hL] at hx
    rw [abs_of_nonneg hx.1]
  rw [heven]
  suffices h0 : ∀ k : Nat, ∫ x in (0 : ℝ)..L, x ^ (2 * k + 1) * Real.exp (-a * x ^ 2) ≤
      (k.factorial : ℝ) / (2 * a ^ (k + 1)) by
    have := h0 m
    linarith [show 2 * ((m.factorial : ℝ) / (2 * a ^ (m + 1))) = (m.factorial : ℝ) / a ^ (m + 1) by field_simp]
  intro k
  induction k with
  | zero =>
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun t : ℝ => -Real.exp (-a * t ^ 2) / (2 * a)) (x * Real.exp (-a * x ^ 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -a * t ^ 2) (-2 * a * x) x := by
        have h0 := (hasDerivAt_pow 2 x).const_mul (-a)
        convert h0 using 1; rw [show (2 : Nat) - 1 = 1 by rfl]; push_cast; ring
      have h2 := (h1.exp.fun_neg).div_const (2 * a)
      convert h2 using 1; field_simp
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ => x * Real.exp (-a * x ^ 2)).intervalIntegrable 0 L)
    simp only [Nat.mul_zero, Nat.zero_add, pow_one, Nat.factorial_zero, Nat.cast_one]
    rw [hval]
    simp only [sq, mul_zero, Real.exp_zero]
    have hnn : 0 ≤ Real.exp (-a * (L * L)) / (2 * a) := by positivity
    linarith [show -Real.exp (-a * (L * L)) / (2 * a) - -1 / (2 * a) = 1 / (2 * a) - Real.exp (-a * (L * L)) / (2 * a) by ring]
  | succ k ih =>
    let u : ℝ → ℝ := fun x => x ^ (2 * k + 2)
    let u' : ℝ → ℝ := fun x => (2 * (k : ℝ) + 2) * x ^ (2 * k + 1)
    let v : ℝ → ℝ := fun x => -Real.exp (-a * x ^ 2) / (2 * a)
    let v' : ℝ → ℝ := fun x => x * Real.exp (-a * x ^ 2)
    have hu : ∀ x ∈ Set.uIcc (0 : ℝ) L, HasDerivAt u (u' x) x := by
      intro x _
      have h := hasDerivAt_pow (2 * k + 2) x
      convert h using 1; unfold u'; rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega]; push_cast; ring
    have hv : ∀ x ∈ Set.uIcc (0 : ℝ) L, HasDerivAt v (v' x) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -a * t ^ 2) (-2 * a * x) x := by
        have h0 := (hasDerivAt_pow 2 x).const_mul (-a)
        convert h0 using 1; rw [show (2 : Nat) - 1 = 1 by rfl]; push_cast; ring
      have h2 := (h1.exp.fun_neg).div_const (2 * a)
      convert h2 using 1; unfold v'; field_simp
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((by unfold u'; fun_prop : Continuous u').intervalIntegrable 0 L)
      ((by unfold v'; fun_prop : Continuous v').intervalIntegrable 0 L)
    have hlhs : ∫ x in (0 : ℝ)..L, x ^ (2 * (k + 1) + 1) * Real.exp (-a * x ^ 2) = ∫ x in (0 : ℝ)..L, u x * v' x := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      unfold u v'; rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, pow_succ]; ring
    have hrhs_int : ∫ x in (0 : ℝ)..L, u' x * v x =
        -(((k + 1 : Nat) : ℝ) / a) * ∫ x in (0 : ℝ)..L, x ^ (2 * k + 1) * Real.exp (-a * x ^ 2) := by
      have hrew : ∀ x : ℝ, u' x * v x = (-(((k + 1 : Nat) : ℝ) / a)) * (x ^ (2 * k + 1) * Real.exp (-a * x ^ 2)) := by
        intro x; unfold u' v; push_cast; field_simp
      simp_rw [hrew, intervalIntegral.integral_const_mul]
    have hbdry : u L * v L - u 0 * v 0 = -(L ^ (2 * k + 2) * Real.exp (-a * L ^ 2) / (2 * a)) := by
      unfold u v; simp only [zero_pow (by omega : 2 * k + 2 ≠ 0), zero_mul, sub_zero]; ring
    rw [hlhs, hibp, hrhs_int, hbdry]
    have hnn : 0 ≤ L ^ (2 * k + 2) * Real.exp (-a * L ^ 2) / (2 * a) := by positivity
    have hmul : (((k + 1 : Nat) : ℝ) / a) * (∫ x in (0 : ℝ)..L, x ^ (2 * k + 1) * Real.exp (-a * x ^ 2)) ≤
        (((k + 1 : Nat) : ℝ) / a) * ((k.factorial : ℝ) / (2 * a ^ (k + 1))) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have hfac : (((k + 1 : Nat) : ℝ) / a) * ((k.factorial : ℝ) / (2 * a ^ (k + 1))) =
        (((k + 1).factorial : Nat) : ℝ) / (2 * a ^ (k + 2)) := by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]; field_simp; ring
    linarith

/-! ## Section 2: Clean exponential-decay bounds without `Real.rpow` -/

/-- For `s > 0` with `s ≤ 10^{-7}`, `exp (-1 / (20000 * s^2)) ≤ s^40`. -/
lemma exp_minor_le_s40 {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 10000000) :
    Real.exp (-1 / (20000 * s ^ 2)) ≤ s ^ 40 := by
  set y := 1 / (20000 * s ^ 2)
  have hy_pos : 0 < y := by unfold y; positivity
  have hs2 : s ^ 2 ≤ 1 / 100000000000000 := by
    have h := pow_le_pow_left₀ (le_of_lt hs0) hs 2
    have h2 : (1 / 10000000 : ℝ) ^ 2 = 1 / 100000000000000 := by norm_num
    linarith
  have hy_ge : 32000000 ≤ y := by
    unfold y
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hexp_ge : (y / 40) ^ 40 ≤ Real.exp y := by
    have h1 : y / 40 ≤ Real.exp (y / 40) := by linarith [Real.add_one_le_exp (y / 40)]
    calc (y / 40) ^ 40 ≤ Real.exp (y / 40) ^ 40 := pow_le_pow_left₀ (by positivity) h1 40
      _ = Real.exp y := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h20000 : (20000 * y) ^ 20 ≤ (y / 40) ^ 40 := by
    have hbase : 20000 * y ≤ (y / 40) ^ 2 := by nlinarith
    calc (20000 * y) ^ 20 ≤ ((y / 40) ^ 2) ^ 20 := pow_le_pow_left₀ (by positivity) hbase 20
      _ = (y / 40) ^ 40 := by rw [← pow_mul]
  have hs40_inv : (20000 * y) ^ 20 = (s ^ 40)⁻¹ := by
    unfold y
    have h1 : 20000 * (1 / (20000 * s ^ 2)) = (s ^ 2)⁻¹ := by field_simp
    rw [h1, inv_pow, ← pow_mul]
  have hle : (s ^ 40)⁻¹ ≤ Real.exp y := by linarith
  have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (s ^ 40)⁻¹) hle
  rw [inv_inv, ← Real.exp_neg] at hinv
  have hneg : -y = -1 / (20000 * s ^ 2) := by unfold y; ring
  rwa [hneg] at hinv

/-- For `s > 0` with `s ≤ 10^{-7}`, `exp (-A0 / s^2) ≤ s^40`. -/
lemma exp_A0_tail_le_s40 {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 10000000) :
    Real.exp (-A0 / s ^ 2) ≤ s ^ 40 := by
  have hle : -A0 / s ^ 2 ≤ -1 / (20000 * s ^ 2) := by
    have hA0 := A0_gt
    have hs2 : 0 < s ^ 2 := by positivity
    rw [div_le_div_iff₀ hs2 (by positivity)]
    nlinarith
  exact (Real.exp_le_exp.mpr hle).trans (exp_minor_le_s40 hs0 hs)

/-- For `s > 0` with `s ≤ 10^{-7}`, `exp (-1 / (40000 * s^4)) ≤ s^20`. -/
lemma exp_minor_half_le_s20 {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 10000000) :
    Real.exp (-1 / (40000 * s ^ 4)) ≤ s ^ 20 := by
  set w := 1 / (40000 * s ^ 4)
  have hs4 : s ^ 4 ≤ 1 / 1000000000000000 := by
    have h := pow_le_pow_left₀ (le_of_lt hs0) hs 4
    have h2 : (1 / 10000000 : ℝ) ^ 4 ≤ 1 / 1000000000000000 := by norm_num
    linarith
  have hw_ge : 4000000 ≤ w := by
    unfold w; rw [le_div_iff₀ (by positivity)]; linarith
  have hexp_ge : (w / 10) ^ 10 ≤ Real.exp w := by
    have h1 : w / 10 ≤ Real.exp (w / 10) := by linarith [Real.add_one_le_exp (w / 10)]
    calc (w / 10) ^ 10 ≤ Real.exp (w / 10) ^ 10 := pow_le_pow_left₀ (by positivity) h1 10
      _ = Real.exp w := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h40000 : (40000 * w) ^ 5 ≤ (w / 10) ^ 10 := by
    have hbase : 40000 * w ≤ (w / 10) ^ 2 := by nlinarith
    calc (40000 * w) ^ 5 ≤ ((w / 10) ^ 2) ^ 5 := pow_le_pow_left₀ (by positivity) hbase 5
      _ = (w / 10) ^ 10 := by rw [← pow_mul]
  have hs20_inv : (40000 * w) ^ 5 = (s ^ 20)⁻¹ := by
    unfold w
    have h1 : 40000 * (1 / (40000 * s ^ 4)) = (s ^ 4)⁻¹ := by field_simp
    rw [h1, inv_pow, ← pow_mul]
  have hle : (s ^ 20)⁻¹ ≤ Real.exp w := by linarith
  have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (s ^ 20)⁻¹) hle
  rw [inv_inv, ← Real.exp_neg] at hinv
  have hneg : -w = -1 / (40000 * s ^ 4) := by unfold w; ring
  rwa [hneg] at hinv

/-! ## Section 3: Inner-arc phase expansion at the saddle point `t = √(A_0 / n)` -/

/-- Exact saddle phase identity: if `n = A_0 / t^2` and `z = t - I * θ`, then
`A_0 / z + n * z = 2 * A_0 / t - (A_0 / t^3) * θ^2 - I * (A_0 / t^4) * θ^3 + (A_0 / t^5) * θ^4 / (1 - I * θ / t)`. -/
lemma saddle_phase_ident {t θ : ℝ} (ht : 0 < t) {n : Nat} (hn : (n : ℝ) = A0 / t ^ 2) :
    let z : ℂ := (t : ℂ) - Complex.I * (θ : ℂ)
    (A0 : ℂ) / z + (n : ℂ) * z =
      ((2 * A0 / t : ℝ) : ℂ) - (((A0 / t ^ 3 * θ ^ 2 : ℝ) : ℂ)) -
        Complex.I * (((A0 / t ^ 4 * θ ^ 3 : ℝ) : ℂ)) +
        (((A0 / t ^ 5 * θ ^ 4 : ℝ) : ℂ)) / (1 - Complex.I * ((θ / t : ℝ) : ℂ)) := by
  intro z
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht
  have hz0 : (t : ℂ) - Complex.I * (θ : ℂ) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h
    simp at hre; linarith
  have h1iu_eq : (1 : ℂ) - Complex.I * ((θ / t : ℝ) : ℂ) = ((t : ℂ) - Complex.I * (θ : ℂ)) / (t : ℂ) := by
    push_cast
    rw [eq_div_iff htC, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ htC]
  have hnC : (n : ℂ) = (A0 : ℂ) / (t : ℂ) ^ 2 := by exact_mod_cast hn
  unfold z
  rw [hnC, h1iu_eq]
  push_cast
  field_simp [htC, hz0]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Inner-arc approximation of `P_cplx (exp (-t + I*θ)) * exp (n*(t - I*θ))` on `|θ| ≤ s^11` (`s^8 = t ≤ 10^{-56}`). -/
lemma inner_phase_approx {s θ : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 10000000)
    (hθ : |θ| ≤ s ^ 11) {n : Nat} (hn : (n : ℝ) = A0 / (s ^ 8) ^ 2) :
    let t := s ^ 8
    let z : ℂ := (t : ℂ) - Complex.I * (θ : ℂ)
    let a := A0 / t ^ 3
    let G : ℂ := (((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) * (((Real.exp (-a * θ ^ 2) : ℝ) : ℂ))
    ‖P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) * Complex.exp ((n : ℂ) * z) -
      G * (1 - Complex.I * (((A0 / t ^ 4 * θ ^ 3 : ℝ) : ℂ)))‖ ≤
      (Real.exp (2 * A0 / t) / Real.sqrt 2) * Real.exp (-a * θ ^ 2) *
        (40 * t + θ ^ 4 / t ^ 5 + 20 * θ ^ 6 / t ^ 8) := by
  intro t z a G
  have ht0 : 0 < t := pow_pos hs0 8
  have ht1 : t ≤ 1 / 10 := by
    calc t = s ^ 8 := rfl
      _ ≤ (1 / 10000000 : ℝ) ^ 8 := pow_le_pow_left₀ (le_of_lt hs0) hs 8
      _ ≤ 1 / 10 := by norm_num
  have hθ_le_t : |θ| ≤ t := by
    calc |θ| ≤ s ^ 11 := hθ
      _ = s ^ 8 * s ^ 3 := by ring
      _ ≤ s ^ 8 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hs0) (by linarith)) (by positivity)
      _ = t := mul_one _
  have hzre : 0 < z.re := by unfold z; simp [ht0]
  have hzim : |z.im| ≤ z.re := by
    unfold z; simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_im,
      Complex.mul_im, one_mul, zero_add, zero_sub, abs_neg]
    exact hθ_le_t
  have hnegz : -(t : ℂ) + Complex.I * (θ : ℂ) = -z := by unfold z; ring
  rw [hnegz, ← exp_logP_eq_P_cplx hzre, ← Complex.exp_add]
  -- Define phase perturbation E = (logP z + n * z) - (2*A0/t - log 2 / 2 - a*θ^2)
  set E_log := logP z - ((Real.pi : ℂ) ^ 2 / (12 * z) - ((Real.log 2 : ℝ) : ℂ) / 2)
  set E_cub : ℂ := -Complex.I * (((A0 / t ^ 4 * θ ^ 3 : ℝ) : ℂ))
  set E_qua : ℂ := (((A0 / t ^ 5 * θ ^ 4 : ℝ) : ℂ)) / (1 - Complex.I * ((θ / t : ℝ) : ℂ))
  set E := E_log + E_cub + E_qua
  have hphase : logP z + (n : ℂ) * z =
      (((2 * A0 / t - Real.log 2 / 2 - a * θ ^ 2 : ℝ) : ℂ)) + E := by
    have hsp := saddle_phase_ident (θ := θ) ht0 hn
    have hA0 : (Real.pi : ℂ) ^ 2 / (12 * z) = (A0 : ℂ) / z := by
      unfold A0; push_cast; rw [div_div]
    unfold E E_log E_cub E_qua a
    rw [hA0]
    dsimp only at hsp
    change (A0 : ℂ) / z + (n : ℂ) * z =
      ((2 * A0 / t : ℝ) : ℂ) - (((A0 / t ^ 3 * θ ^ 2 : ℝ) : ℂ)) -
        Complex.I * (((A0 / t ^ 4 * θ ^ 3 : ℝ) : ℂ)) +
        (((A0 / t ^ 5 * θ ^ 4 : ℝ) : ℂ)) / (1 - Complex.I * ((θ / t : ℝ) : ℂ)) at hsp
    push_cast at hsp ⊢
    linear_combination hsp
  have hG_eq : G = Complex.exp (((2 * A0 / t - Real.log 2 / 2 - a * θ ^ 2 : ℝ) : ℂ)) := by
    unfold G
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
    congr 1
    rw [show 2 * A0 / t - Real.log 2 / 2 - a * θ ^ 2 =
        (2 * A0 / t - Real.log 2 / 2) + (-a * θ ^ 2) by ring,
      Real.exp_add, Real.exp_sub]
    -- exp(log 2 / 2) = √2
    have hsq2 : Real.exp (Real.log 2 / 2) = Real.sqrt 2 := by
      have h1 : Real.exp (Real.log 2 / 2) ^ 2 = 2 := by
        rw [← Real.exp_nat_mul]; push_cast
        rw [show (2 : ℝ) * (Real.log 2 / 2) = Real.log 2 by ring, Real.exp_log (by norm_num)]
      calc Real.exp (Real.log 2 / 2)
          = Real.sqrt (Real.exp (Real.log 2 / 2) ^ 2) := (Real.sqrt_sq (le_of_lt (Real.exp_pos _))).symm
        _ = Real.sqrt 2 := by rw [h1]
    rw [hsq2]
  rw [hphase, Complex.exp_add, ← hG_eq]
  have hfac : G * Complex.exp E - G * (1 - Complex.I * (((A0 / t ^ 4 * θ ^ 3 : ℝ) : ℂ))) =
      G * ((Complex.exp E - 1 - E) + (E_log + E_qua)) := by
    unfold E E_cub; ring
  rw [hfac, norm_mul]
  have hG_norm : ‖G‖ = (Real.exp (2 * A0 / t) / Real.sqrt 2) * Real.exp (-a * θ ^ 2) := by
    unfold G
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hG_norm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- Bound ‖E_log‖, ‖E_cub‖, ‖E_qua‖
  have hzn : ‖z‖ ≤ 2 * t := by
    unfold z
    calc ‖(t : ℂ) - Complex.I * (θ : ℂ)‖ ≤ ‖(t : ℂ)‖ + ‖Complex.I * (θ : ℂ)‖ := norm_sub_le _ _
      _ = t + |θ| := by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0), norm_mul,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * t := by linarith
  have hElog : ‖E_log‖ ≤ 2 * t := (norm_logP_asymp hzre hzim).trans hzn
  have hEcub : ‖E_cub‖ ≤ |θ| ^ 3 / t ^ 4 := by
    unfold E_cub
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_div, abs_of_pos A0_pos, abs_of_pos (pow_pos ht0 4), abs_pow]
    have hA0 := A0_lt
    have hrew : A0 / t ^ 4 * |θ| ^ 3 = A0 * (|θ| ^ 3 / t ^ 4) := by ring
    have hnn : 0 ≤ |θ| ^ 3 / t ^ 4 := by positivity
    nlinarith
  have hEcub_small : ‖E_cub‖ ≤ 1 / 10 := by
    have h1 : |θ| ^ 3 / t ^ 4 ≤ s := by
      have hp : |θ| ^ 3 ≤ (s ^ 11) ^ 3 := pow_le_pow_left₀ (abs_nonneg θ) hθ 3
      calc |θ| ^ 3 / t ^ 4 ≤ (s ^ 11) ^ 3 / (s ^ 8) ^ 4 :=
            div_le_div_of_nonneg_right hp (by positivity)
        _ = s := by field_simp <;> ring
    linarith
  have hEqua : ‖E_qua‖ ≤ θ ^ 4 / t ^ 5 := by
    have hA0_pos : 0 < A0 := A0_pos
    unfold E_qua
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hden : 1 ≤ ‖(1 : ℂ) - Complex.I * ((θ / t : ℝ) : ℂ)‖ := by
      have hre : ((1 : ℂ) - Complex.I * ((θ / t : ℝ) : ℂ)).re = 1 := by simp
      rw [← hre]; exact Complex.re_le_norm _
    have h1 : A0 / t ^ 5 * θ ^ 4 / ‖(1 : ℂ) - Complex.I * ((θ / t : ℝ) : ℂ)‖ ≤ A0 / t ^ 5 * θ ^ 4 :=
      div_le_self (by positivity) hden
    have hA0 := A0_lt
    have hrew : A0 / t ^ 5 * θ ^ 4 = A0 * (θ ^ 4 / t ^ 5) := by ring
    have hnn : 0 ≤ θ ^ 4 / t ^ 5 := by positivity
    nlinarith
  have hEqua_small : ‖E_qua‖ ≤ 1 / 10 := by
    have h1 : θ ^ 4 / t ^ 5 ≤ s ^ 4 := by
      have hp : θ ^ 4 ≤ (s ^ 11) ^ 4 := by
        rw [show θ ^ 4 = |θ| ^ 4 by rw [show (4 : Nat) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
        exact pow_le_pow_left₀ (abs_nonneg θ) hθ 4
      calc θ ^ 4 / t ^ 5 ≤ (s ^ 11) ^ 4 / (s ^ 8) ^ 5 :=
            div_le_div_of_nonneg_right hp (by positivity)
        _ = s ^ 4 := by field_simp <;> ring
    have hs4 : s ^ 4 ≤ 1 / 10 := by
      calc s ^ 4 ≤ (1 / 10000000 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt hs0) hs 4
        _ ≤ 1 / 10 := by norm_num
    linarith
  have hEn : ‖E‖ ≤ 1 := by
    unfold E
    have t1 := norm_add_le (E_log + E_cub) E_qua
    have t2 := norm_add_le E_log E_cub
    linarith
  have hexp_lin := norm_exp_sub_linear_le hEn
  have hEsq : ‖E‖ ^ 2 ≤ 3 * (‖E_log‖ ^ 2 + ‖E_cub‖ ^ 2 + ‖E_qua‖ ^ 2) := by
    have hsum : ‖E‖ ≤ ‖E_log‖ + ‖E_cub‖ + ‖E_qua‖ :=
      (norm_add_le _ _).trans (by linarith [norm_add_le E_log E_cub])
    have hsq1 : ‖E‖ ^ 2 ≤ (‖E_log‖ + ‖E_cub‖ + ‖E_qua‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hsum 2
    nlinarith [sq_nonneg (‖E_log‖ - ‖E_cub‖), sq_nonneg (‖E_cub‖ - ‖E_qua‖), sq_nonneg (‖E_log‖ - ‖E_qua‖)]
  have h1 : ‖E_log‖ ^ 2 ≤ 4 * t := by
    have h : ‖E_log‖ ^ 2 ≤ (2 * t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hElog 2
    nlinarith
  have h2 : ‖E_cub‖ ^ 2 ≤ θ ^ 6 / t ^ 8 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hEcub 2
    have heq : (|θ| ^ 3 / t ^ 4) ^ 2 = θ ^ 6 / t ^ 8 := by
      rw [div_pow, ← pow_mul, ← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, sq_abs, ← pow_mul]
    linarith
  have h3 : ‖E_qua‖ ^ 2 ≤ θ ^ 6 / t ^ 8 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hEqua 2
    have hθ2 : θ ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs θ]; exact pow_le_pow_left₀ (abs_nonneg θ) hθ_le_t 2
    have hquot : (θ ^ 4 / t ^ 5) ^ 2 ≤ θ ^ 6 / t ^ 8 := by
      have h1 : (θ ^ 4 / t ^ 5) ^ 2 = (θ ^ 6 / t ^ 8) * (θ ^ 2 / t ^ 2) := by field_simp <;> ring
      have hrat : θ ^ 2 / t ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hθ2
      rw [h1]; nlinarith [show 0 ≤ θ ^ 6 / t ^ 8 by positivity]
    linarith
  have htri1 := norm_add_le (Complex.exp E - 1 - E) (E_log + E_qua)
  have htri2 := norm_add_le E_log E_qua
  linarith [show 0 ≤ t by positivity, show 0 ≤ θ ^ 4 / t ^ 5 by positivity, show 0 ≤ θ ^ 6 / t ^ 8 by positivity,
    show 20 * θ ^ 6 / t ^ 8 = 20 * (θ ^ 6 / t ^ 8) by ring]

/-- Coarser inner-arc bound `‖P(e^{-t+iθ}) e^{nz} - G‖ ≤ G * (40 t + 3 |θ|^3 / t^4)` on `|θ| ≤ s^11`. -/
lemma inner_phase_coarse {s θ : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 10000000)
    (hθ : |θ| ≤ s ^ 11) {n : Nat} (hn : (n : ℝ) = A0 / (s ^ 8) ^ 2) :
    let t := s ^ 8
    let z : ℂ := (t : ℂ) - Complex.I * (θ : ℂ)
    let a := A0 / t ^ 3
    let G : ℂ := (((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) * (((Real.exp (-a * θ ^ 2) : ℝ) : ℂ))
    ‖P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) * Complex.exp ((n : ℂ) * z) - G‖ ≤
      (Real.exp (2 * A0 / t) / Real.sqrt 2) * Real.exp (-a * θ ^ 2) *
        (40 * t + 3 * |θ| ^ 3 / t ^ 4) := by
  intro t z a G
  have hfin := inner_phase_approx hs0 hs hθ hn
  have ht0 : 0 < t := pow_pos hs0 8
  have hθ_le_t : |θ| ≤ t := by
    calc |θ| ≤ s ^ 11 := hθ
      _ = s ^ 8 * s ^ 3 := by ring
      _ ≤ s ^ 8 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hs0) (by linarith)) (by positivity)
      _ = t := mul_one _
  have hG_norm : ‖G‖ = (Real.exp (2 * A0 / t) / Real.sqrt 2) * Real.exp (-a * θ ^ 2) := by
    unfold G; rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hcub : ‖G * (Complex.I * (((A0 / t ^ 4 * θ ^ 3 : ℝ) : ℂ)))‖ ≤
      (Real.exp (2 * A0 / t) / Real.sqrt 2) * Real.exp (-a * θ ^ 2) * (|θ| ^ 3 / t ^ 4) := by
    rw [norm_mul, hG_norm, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_div, abs_of_pos A0_pos, abs_of_pos (pow_pos ht0 4), abs_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hA0 := A0_lt
    have hrew : A0 / t ^ 4 * |θ| ^ 3 = A0 * (|θ| ^ 3 / t ^ 4) := by ring
    have hnn : 0 ≤ |θ| ^ 3 / t ^ 4 := by positivity
    nlinarith
  have hrew : P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) * Complex.exp ((n : ℂ) * z) - G =
      (P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) * Complex.exp ((n : ℂ) * z) -
        G * (1 - Complex.I * (((A0 / t ^ 4 * θ ^ 3 : ℝ) : ℂ)))) -
      G * (Complex.I * (((A0 / t ^ 4 * θ ^ 3 : ℝ) : ℂ))) := by ring
  rw [hrew]
  have htri := norm_sub_le
    (P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) * Complex.exp ((n : ℂ) * z) -
      G * (1 - Complex.I * (((A0 / t ^ 4 * θ ^ 3 : ℝ) : ℂ))))
    (G * (Complex.I * (((A0 / t ^ 4 * θ ^ 3 : ℝ) : ℂ))))
  have h4_le : θ ^ 4 / t ^ 5 ≤ |θ| ^ 3 / t ^ 4 := by
    have h1 : θ ^ 4 = |θ| ^ 3 * |θ| := by
      rw [show (4 : Nat) = 2 * 2 by rfl, pow_mul, ← sq_abs θ, ← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_succ]
    rw [h1]
    have : |θ| ^ 3 * |θ| ≤ |θ| ^ 3 * t := mul_le_mul_of_nonneg_left hθ_le_t (by positivity)
    calc |θ| ^ 3 * |θ| / t ^ 5 ≤ |θ| ^ 3 * t / t ^ 5 := div_le_div_of_nonneg_right this (by positivity)
      _ = |θ| ^ 3 / t ^ 4 := by field_simp
  have h6_le : 20 * θ ^ 6 / t ^ 8 ≤ |θ| ^ 3 / t ^ 4 := by
    have h1 : θ ^ 6 = |θ| ^ 3 * |θ| ^ 3 := by
      rw [show (6 : Nat) = 2 * 3 by rfl, pow_mul, ← sq_abs θ, ← pow_mul, show 2 * 3 = 3 + 3 by rfl, pow_add]
    have h2 : 20 * |θ| ^ 3 ≤ t ^ 4 := by
      have hp : |θ| ^ 3 ≤ (s ^ 11) ^ 3 := pow_le_pow_left₀ (abs_nonneg θ) hθ 3
      have hs1 : 20 * s ≤ 1 := by linarith
      calc 20 * |θ| ^ 3 ≤ 20 * (s ^ 11) ^ 3 := by linarith
        _ = (20 * s) * s ^ 32 := by ring
        _ ≤ 1 * s ^ 32 := mul_le_mul_of_nonneg_right hs1 (by positivity)
        _ = (s ^ 8) ^ 4 := by ring
    rw [h1]
    calc 20 * (|θ| ^ 3 * |θ| ^ 3) / t ^ 8 = (|θ| ^ 3 / t ^ 4) * (20 * |θ| ^ 3 / t ^ 4) := by field_simp
      _ ≤ (|θ| ^ 3 / t ^ 4) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr h2) (by positivity)
      _ = |θ| ^ 3 / t ^ 4 := mul_one _
  have hGnn : 0 ≤ (Real.exp (2 * A0 / t) / Real.sqrt 2) * Real.exp (-a * θ ^ 2) := by positivity
  have hsum_in : (40 * t + θ ^ 4 / t ^ 5 + 20 * θ ^ 6 / t ^ 8) + |θ| ^ 3 / t ^ 4 ≤
      40 * t + 3 * |θ| ^ 3 / t ^ 4 := by
    linarith [show 3 * |θ| ^ 3 / t ^ 4 = 3 * (|θ| ^ 3 / t ^ 4) by ring]
  have hmul := mul_le_mul_of_nonneg_left hsum_in hGnn
  linarith [htri, hfin, hcub, hmul,
    show (Real.exp (2 * A0 / t) / Real.sqrt 2) * Real.exp (-a * θ ^ 2) *
        ((40 * t + θ ^ 4 / t ^ 5 + 20 * θ ^ 6 / t ^ 8) + |θ| ^ 3 / t ^ 4) =
      (Real.exp (2 * A0 / t) / Real.sqrt 2) * Real.exp (-a * θ ^ 2) *
        (40 * t + θ ^ 4 / t ^ 5 + 20 * θ ^ 6 / t ^ 8) +
      (Real.exp (2 * A0 / t) / Real.sqrt 2) * Real.exp (-a * θ ^ 2) * (|θ| ^ 3 / t ^ 4) by ring]

/-! ## Section 4: Saddle-point asymptotics for `q(n)`, `Q_1(n)`, and `q(n) - q(n - 1)` -/

/-- Helper to split `∫_{-π}^π f` into inner `∫_{-L}^L f` and outer `∫_{-π}^{-L} f + ∫_L^π f`. -/
private lemma integral_split_symm {f : ℝ → ℂ} {L : ℝ} (_hL0 : 0 ≤ L) (_hLpi : L ≤ Real.pi)
    (hf : Continuous f) :
    ∫ θ in (-Real.pi)..Real.pi, f θ =
      (∫ θ in (-L)..L, f θ) + (∫ θ in (-Real.pi)..(-L), f θ) + (∫ θ in L..Real.pi, f θ) := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-Real.pi) (-L)) (hf.intervalIntegrable (μ := volume) (-L) L)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (-Real.pi) L) (hf.intervalIntegrable (μ := volume) L Real.pi)
  linear_combination -(h1 + h2)

/-- Outer-arc norm bound for `P_cplx (exp (-t + I*θ)) * exp (n*(t - I*θ))` on `s^11 ≤ |θ| ≤ π`. -/
private lemma outer_arc_P_norm_le {s θ : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 10000000)
    (hθ_lo : s ^ 11 ≤ |θ|) (hθ_hi : |θ| ≤ Real.pi) {n : Nat} (hn : (n : ℝ) = A0 / (s ^ 8) ^ 2) :
    let t := s ^ 8
    ‖P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
      Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ)))‖ ≤
      2 * Real.exp (2 * A0 / t) * s ^ 40 := by
  intro t
  have ht0 : 0 < t := pow_pos hs0 8
  have ht1 : t ≤ 1 / 10 := by
    calc t = s ^ 8 := rfl
      _ ≤ (1 / 10000000 : ℝ) ^ 8 := pow_le_pow_left₀ (le_of_lt hs0) hs 8
      _ ≤ 1 / 10 := by norm_num
  rw [norm_mul, Complex.norm_exp]
  have hre_n : ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ))).re = A0 / t := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hn]; unfold t; field_simp
  rw [hre_n]
  have hmin := norm_P_cplx_minor ht0 ht1 hθ_hi
  have hPre := P_cplx_real_le_exp ht0
  have hmin_ge : 1 / s ^ 2 ≤ min (θ ^ 2 / t ^ 3) (1 / t) := by
    apply le_min
    · have hθ2 : (s ^ 11) ^ 2 ≤ θ ^ 2 := by
        rw [← sq_abs θ]; exact pow_le_pow_left₀ (by positivity) hθ_lo 2
      calc 1 / s ^ 2 = (s ^ 11) ^ 2 / (s ^ 8) ^ 3 := by field_simp
        _ ≤ θ ^ 2 / t ^ 3 := div_le_div_of_nonneg_right hθ2 (by positivity)
    · have : s ^ 8 ≤ s ^ 2 := by
        calc s ^ 8 = s ^ 2 * s ^ 6 := by ring
          _ ≤ s ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hs0) (by linarith)) (by positivity)
          _ = s ^ 2 := mul_one _
      exact one_div_le_one_div_of_le (by positivity) this
  have hexp_min : Real.exp (-min (θ ^ 2 / t ^ 3) (1 / t) / 20000) ≤ s ^ 40 := by
    have h1 : -min (θ ^ 2 / t ^ 3) (1 / t) / 20000 ≤ -1 / (20000 * s ^ 2) := by
      have : -min (θ ^ 2 / t ^ 3) (1 / t) ≤ -(1 / s ^ 2) := neg_le_neg hmin_ge
      linarith [show -(1 / s ^ 2) / 20000 = -1 / (20000 * s ^ 2) by field_simp]
    exact (Real.exp_le_exp.mpr h1).trans (exp_minor_le_s40 hs0 hs)
  have hPre_le : (P_cplx (Complex.exp (-(t : ℂ)))).re ≤ 2 * Real.exp (A0 / t) := by
    have h1 : Real.pi ^ 2 / (12 * t) - Real.log 2 / 2 + t ≤ A0 / t + t := by
      unfold A0
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith [show Real.pi ^ 2 / (12 * t) = Real.pi ^ 2 / 12 / t by field_simp]
    have h2 : Real.exp t ≤ 2 := by
      have h1t : 1 / 2 ≤ 1 - t := by linarith
      have hge : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      have hinv := inv_anti₀ (by linarith : (0 : ℝ) < 1 / 2) (le_trans h1t hge)
      rw [Real.exp_neg, one_div, inv_inv, inv_inv] at hinv
      exact hinv
    calc (P_cplx (Complex.exp (-(t : ℂ)))).re
        ≤ Real.exp (Real.pi ^ 2 / (12 * t) - Real.log 2 / 2 + t) := hPre
      _ ≤ Real.exp (A0 / t + t) := Real.exp_le_exp.mpr h1
      _ = Real.exp (A0 / t) * Real.exp t := Real.exp_add _ _
      _ ≤ Real.exp (A0 / t) * 2 := mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos _))
      _ = 2 * Real.exp (A0 / t) := mul_comm _ _
  have hP_le : ‖P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)))‖ ≤ 2 * Real.exp (A0 / t) * s ^ 40 := by
    have h1 := le_trans hmin (mul_le_mul_of_nonneg_right hPre_le (le_of_lt (Real.exp_pos _)))
    have h2 := mul_le_mul_of_nonneg_left hexp_min (show 0 ≤ 2 * Real.exp (A0 / t) by positivity)
    exact le_trans h1 h2
  calc ‖P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)))‖ * Real.exp (A0 / t)
      ≤ (2 * Real.exp (A0 / t) * s ^ 40) * Real.exp (A0 / t) :=
        mul_le_mul_of_nonneg_right hP_le (le_of_lt (Real.exp_pos _))
    _ = 2 * (Real.exp (A0 / t) * Real.exp (A0 / t)) * s ^ 40 := by ring
    _ = 2 * Real.exp (2 * A0 / t) * s ^ 40 := by
        rw [← Real.exp_add, show A0 / t + A0 / t = 2 * A0 / t by ring]

set_option maxHeartbeats 800000 in
/-- **Saddle-point asymptotic for `q(n)`**: for `s := √(√(√t))` with `s ≤ 10^{-7}` and `n = A_0 / t^2`,
`|(q(n) : ℝ) - (1 / (2 π √2)) √(π / A_0) t^{3/2} e^{2 A_0 / t}| ≤ 200 * t^{5/2} e^{2 A_0 / t}`. -/
theorem qodd_asymp {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 10000000) {n : Nat} (hn : (n : ℝ) = A0 / (s ^ 8) ^ 2) :
    let t := s ^ 8
    |(Spec.qodd n : ℝ) - (1 / (2 * Real.pi * Real.sqrt 2)) * Real.sqrt (Real.pi / A0) *
        s ^ 12 * Real.exp (2 * A0 / t)| ≤ 200 * s ^ 20 * Real.exp (2 * A0 / t) := by
  intro t
  have ht0 : 0 < t := pow_pos hs0 8
  have hA0_pos : 0 < A0 := A0_pos
  set L := s ^ 11
  set a := A0 / t ^ 3
  have hL0 : 0 < L := pow_pos hs0 11
  have hLpi : L ≤ Real.pi := by
    have h1 : s ^ 11 ≤ 1 := pow_le_one₀ (le_of_lt hs0) (by linarith)
    linarith [Real.pi_gt_three]
  have ha0 : 0 < a := by unfold a; positivity
  -- Use qodd_eq_integral and split [-π, π] into [-L, L] and outer arcs
  have hq := qodd_eq_integral ht0 n
  set f : ℝ → ℂ := fun θ =>
    P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
      Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ)))
  have hf_cont : Continuous f := (continuous_P_cplx_circle ht0).mul (by fun_prop)
  set G_fn : ℝ → ℂ := fun θ =>
    (((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) * (((Real.exp (-a * θ ^ 2) : ℝ) : ℂ))
  set M_fn : ℝ → ℂ := fun θ => G_fn θ * (1 - Complex.I * (((A0 / t ^ 4 * θ ^ 3 : ℝ) : ℂ)))
  -- Compute ∫_{-L}^L M_fn = (exp(2A0/t)/√2) * ∫_{-L}^L exp(-a θ^2) dθ (odd term vanishes!)
  have hM_int : ∫ θ in (-L)..L, M_fn θ =
      (((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) *
        ((∫ θ in (-L)..L, Real.exp (-a * θ ^ 2) : ℝ) : ℂ) := by
    have hsplit_M : ∀ θ : ℝ, M_fn θ =
        G_fn θ - (G_fn θ * (Complex.I * (((A0 / t ^ 4 * θ ^ 3 : ℝ) : ℂ)))) := fun θ => by unfold M_fn; ring
    simp_rw [hsplit_M]
    rw [intervalIntegral.integral_sub ((by unfold G_fn; fun_prop : Continuous G_fn).intervalIntegrable (-L) L)
      ((by unfold G_fn; fun_prop : Continuous fun θ => G_fn θ * (Complex.I * (((A0 / t ^ 4 * θ ^ 3 : ℝ) : ℂ)))).intervalIntegrable (-L) L)]
    have hodd : ∫ θ in (-L)..L, G_fn θ * (Complex.I * (((A0 / t ^ 4 * θ ^ 3 : ℝ) : ℂ))) = 0 := by
      apply integral_odd_symm
      intro θ; unfold G_fn; push_cast; rw [neg_sq]; ring
    rw [hodd, sub_zero]
    unfold G_fn
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  -- Bound the main difference as a complex norm (then take real part / abs!)
  set mainR : ℝ := (1 / (2 * Real.pi * Real.sqrt 2)) * Real.sqrt (Real.pi / A0) * s ^ 12 * Real.exp (2 * A0 / t)
  have habs_le_norm : |(Spec.qodd n : ℝ) - mainR| = ‖(Spec.qodd n : ℂ) - (mainR : ℂ)‖ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [habs_le_norm, hq, integral_split_symm (le_of_lt hL0) hLpi hf_cont]
  -- Identify mainR = (2π)⁻¹ * (exp(2A0/t)/√2) * √(π/a)
  have hsqrt_a : Real.sqrt (Real.pi / a) = Real.sqrt (Real.pi / A0) * s ^ 12 := by
    unfold a t
    have h1 : Real.pi / (A0 / (s ^ 8) ^ 3) = (Real.pi / A0) * (s ^ 12) ^ 2 := by field_simp <;> ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hmainC : (mainR : ℂ) = ((2 * Real.pi : ℂ))⁻¹ *
      ((((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) * ((Real.sqrt (Real.pi / a) : ℝ) : ℂ)) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt Real.pi_pos
    have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    unfold mainR; rw [hsqrt_a]; push_cast; field_simp <;> ring
  rw [hmainC]
  have hregrp :
      ((2 * Real.pi : ℂ))⁻¹ * ((∫ θ in (-L)..L, f θ) + (∫ θ in (-Real.pi)..(-L), f θ) + (∫ θ in L..Real.pi, f θ)) -
        ((2 * Real.pi : ℂ))⁻¹ * ((((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) * ((Real.sqrt (Real.pi / a) : ℝ) : ℂ)) =
      ((2 * Real.pi : ℂ))⁻¹ * (
        (∫ θ in (-L)..L, (f θ - M_fn θ)) +
        ((((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) *
          (((∫ θ in (-L)..L, Real.exp (-a * θ ^ 2)) - Real.sqrt (Real.pi / a) : ℝ) : ℂ)) +
        (∫ θ in (-Real.pi)..(-L), f θ) +
        (∫ θ in L..Real.pi, f θ)) := by
    rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable (-L) L)
      ((by unfold M_fn G_fn; fun_prop : Continuous M_fn).intervalIntegrable (-L) L), hM_int]
    push_cast; ring
  rw [hregrp, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
  -- Bound each of the 4 terms inside the parenthesis!
  -- Term 1: ‖∫_{-L}^L (f - M_fn)‖ ≤ (exp(2A0/t)/√2) * √(π/a) * (40 t + (3/(4a^2))/t^5 + 20*(15/(8a^3))/t^8)
  have hT1 : ‖∫ θ in (-L)..L, (f θ - M_fn θ)‖ ≤ 500 * s ^ 20 * Real.exp (2 * A0 / t) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun θ => f θ - M_fn θ) (by linarith : -L ≤ L)
    have hpt : ∀ θ ∈ Set.Icc (-L) L, ‖f θ - M_fn θ‖ ≤
        (Real.exp (2 * A0 / t) / Real.sqrt 2) *
          (40 * t * Real.exp (-a * θ ^ 2) + (1 / t ^ 5) * (θ ^ 4 * Real.exp (-a * θ ^ 2)) +
            (20 / t ^ 8) * (θ ^ 6 * Real.exp (-a * θ ^ 2))) := by
      intro θ hθ
      have hθabs : |θ| ≤ s ^ 11 := abs_le.mpr hθ
      have hb := inner_phase_approx hs0 hs hθabs hn
      calc ‖f θ - M_fn θ‖
          ≤ (Real.exp (2 * A0 / t) / Real.sqrt 2) * Real.exp (-a * θ ^ 2) *
              (40 * t + θ ^ 4 / t ^ 5 + 20 * θ ^ 6 / t ^ 8) := hb
        _ = (Real.exp (2 * A0 / t) / Real.sqrt 2) *
              (40 * t * Real.exp (-a * θ ^ 2) + (1 / t ^ 5) * (θ ^ 4 * Real.exp (-a * θ ^ 2)) +
                (20 / t ^ 8) * (θ ^ 6 * Real.exp (-a * θ ^ 2))) := by ring
    have hmono : ∫ θ in (-L)..L, ‖f θ - M_fn θ‖ ≤
        (Real.exp (2 * A0 / t) / Real.sqrt 2) * (
          40 * t * (∫ θ in (-L)..L, Real.exp (-a * θ ^ 2)) +
          (1 / t ^ 5) * (∫ θ in (-L)..L, θ ^ 4 * Real.exp (-a * θ ^ 2)) +
          (20 / t ^ 8) * (∫ θ in (-L)..L, θ ^ 6 * Real.exp (-a * θ ^ 2))) := by
      have hi1 : IntervalIntegrable (fun θ : ℝ => 40 * t * Real.exp (-a * θ ^ 2)) volume (-L) L :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun θ : ℝ => (1 / t ^ 5) * (θ ^ 4 * Real.exp (-a * θ ^ 2))) volume (-L) L :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun θ : ℝ => (20 / t ^ 8) * (θ ^ 6 * Real.exp (-a * θ ^ 2))) volume (-L) L :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hM_cont : Continuous M_fn := by unfold M_fn G_fn; fun_prop
      have hle := intervalIntegral.integral_mono_on (by linarith)
        ((hf_cont.sub hM_cont).norm.intervalIntegrable (-L) L)
        ((hi1.add hi2).add hi3 |>.const_mul _) hpt
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hle
      exact hle
    have hg0 := integral_gaussian_symm_le ha0 (le_of_lt hL0)
    have hg4 := integral_gaussian_pow4_le ha0 (le_of_lt hL0)
    have hg6 := integral_gaussian_pow6_le ha0 (le_of_lt hL0)
    have ha_inv : 1 / a ≤ 2 * t ^ 3 := by
      unfold a; rw [one_div_div, div_le_iff₀ A0_pos]; nlinarith [A0_gt, pow_pos ht0 3]
    have ha_inv2 : 1 / a ^ 2 ≤ 4 * t ^ 6 := by
      have h := pow_le_pow_left₀ (by positivity) ha_inv 2
      calc 1 / a ^ 2 = (1 / a) ^ 2 := by field_simp
        _ ≤ (2 * t ^ 3) ^ 2 := h
        _ = 4 * t ^ 6 := by ring
    have ha_inv3 : 1 / a ^ 3 ≤ 8 * t ^ 9 := by
      have h := pow_le_pow_left₀ (by positivity) ha_inv 3
      calc 1 / a ^ 3 = (1 / a) ^ 3 := by field_simp
        _ ≤ (2 * t ^ 3) ^ 3 := h
        _ = 8 * t ^ 9 := by ring
    have hbrack :
        40 * t * (∫ θ in (-L)..L, Real.exp (-a * θ ^ 2)) +
        (1 / t ^ 5) * (∫ θ in (-L)..L, θ ^ 4 * Real.exp (-a * θ ^ 2)) +
        (20 / t ^ 8) * (∫ θ in (-L)..L, θ ^ 6 * Real.exp (-a * θ ^ 2)) ≤
        (40 + 3 + 300) * t * Real.sqrt (Real.pi / a) := by
      have hb1 : 40 * t * (∫ θ in (-L)..L, Real.exp (-a * θ ^ 2)) ≤ 40 * t * Real.sqrt (Real.pi / a) :=
        mul_le_mul_of_nonneg_left hg0 (by positivity)
      have hb2 : (1 / t ^ 5) * (∫ θ in (-L)..L, θ ^ 4 * Real.exp (-a * θ ^ 2)) ≤ 3 * t * Real.sqrt (Real.pi / a) := by
        have h1' := mul_le_mul_of_nonneg_left hg4 (show 0 ≤ 1 / t ^ 5 by positivity)
        have h2' : (1 / t ^ 5) * ((3 / (4 * a ^ 2)) * Real.sqrt (Real.pi / a)) =
            (3 / 4) * (1 / t ^ 5) * (1 / a ^ 2) * Real.sqrt (Real.pi / a) := by field_simp <;> ring
        have h3' : (3 / 4) * (1 / t ^ 5) * (1 / a ^ 2) ≤ 3 * t := by
          have hmul := mul_le_mul_of_nonneg_left ha_inv2 (show 0 ≤ (3 / 4) * (1 / t ^ 5) by positivity)
          have heq : (3 / 4) * (1 / t ^ 5) * (4 * t ^ 6) = 3 * t := by field_simp <;> ring
          exact hmul.trans (le_of_eq heq)
        exact (h1'.trans (le_of_eq h2')).trans (mul_le_mul_of_nonneg_right h3' (Real.sqrt_nonneg _))
      have hb3 : (20 / t ^ 8) * (∫ θ in (-L)..L, θ ^ 6 * Real.exp (-a * θ ^ 2)) ≤ 300 * t * Real.sqrt (Real.pi / a) := by
        have h1' := mul_le_mul_of_nonneg_left hg6 (show 0 ≤ 20 / t ^ 8 by positivity)
        have h2' : (20 / t ^ 8) * ((15 / (8 * a ^ 3)) * Real.sqrt (Real.pi / a)) =
            (75 / 2) * (1 / t ^ 8) * (1 / a ^ 3) * Real.sqrt (Real.pi / a) := by field_simp <;> ring
        have h3' : (75 / 2) * (1 / t ^ 8) * (1 / a ^ 3) ≤ 300 * t := by
          have hmul := mul_le_mul_of_nonneg_left ha_inv3 (show 0 ≤ (75 / 2) * (1 / t ^ 8) by positivity)
          have heq : (75 / 2) * (1 / t ^ 8) * (8 * t ^ 9) = 300 * t := by field_simp <;> ring
          exact hmul.trans (le_of_eq heq)
        exact (h1'.trans (le_of_eq h2')).trans (mul_le_mul_of_nonneg_right h3' (Real.sqrt_nonneg _))
      linarith only [hb1, hb2, hb3, show (40 + 3 + 300) * t * Real.sqrt (Real.pi / a) =
        40 * t * Real.sqrt (Real.pi / a) + 3 * t * Real.sqrt (Real.pi / a) +
          300 * t * Real.sqrt (Real.pi / a) by ring]
    have hsqrt_le2 : Real.sqrt (Real.pi / A0) ≤ 2 := by
      have h1 : Real.pi / A0 ≤ 4 := by
        unfold A0
        have hpi : (3.1 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
        have : Real.pi / (Real.pi ^ 2 / 12) = 12 / Real.pi := by field_simp
        rw [this, div_le_iff₀ Real.pi_pos]; linarith
      calc Real.sqrt (Real.pi / A0) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h1
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqa_le2 : Real.sqrt (Real.pi / a) ≤ 2 * s ^ 12 := by
      rw [hsqrt_a]; exact mul_le_mul_of_nonneg_right hsqrt_le2 (pow_nonneg (le_of_lt hs0) 12)
    have hsqrt2_ge : (1.4 : ℝ) ≤ Real.sqrt 2 := by
      rw [show (1.4 : ℝ) = Real.sqrt (1.4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hcomb2 : (Real.exp (2 * A0 / t) / Real.sqrt 2) * ((40 + 3 + 300) * t * Real.sqrt (Real.pi / a)) ≤
        500 * s ^ 20 * Real.exp (2 * A0 / t) := by
      have h1' : (40 + 3 + 300) * t * Real.sqrt (Real.pi / a) ≤ 686 * s ^ 20 := by
        have : t * Real.sqrt (Real.pi / a) ≤ s ^ 8 * (2 * s ^ 12) :=
          mul_le_mul_of_nonneg_left hsqa_le2 (le_of_lt ht0)
        have heq : s ^ 8 * (2 * s ^ 12) = 2 * s ^ 20 := by ring
        linarith [show (40 + 3 + 300) * t * Real.sqrt (Real.pi / a) =
          343 * (t * Real.sqrt (Real.pi / a)) by ring]
      have h2' : Real.exp (2 * A0 / t) / Real.sqrt 2 ≤ Real.exp (2 * A0 / t) / 1.4 :=
        div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (by norm_num) hsqrt2_ge
      calc (Real.exp (2 * A0 / t) / Real.sqrt 2) * ((40 + 3 + 300) * t * Real.sqrt (Real.pi / a))
          ≤ (Real.exp (2 * A0 / t) / 1.4) * (686 * s ^ 20) :=
            mul_le_mul h2' h1' (by positivity) (by positivity)
        _ = 490 * s ^ 20 * Real.exp (2 * A0 / t) := by ring
        _ ≤ 500 * s ^ 20 * Real.exp (2 * A0 / t) :=
            mul_le_mul_of_nonneg_right (by linarith [pow_nonneg (le_of_lt hs0) 20]) (le_of_lt (Real.exp_pos _))
    exact (h1.trans hmono).trans ((mul_le_mul_of_nonneg_left hbrack (by positivity)).trans hcomb2)
  -- Term 2: Gaussian tail on |θ| ≥ L
  have hT2 : ‖(((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) *
      (((∫ θ in (-L)..L, Real.exp (-a * θ ^ 2)) - Real.sqrt (Real.pi / a) : ℝ) : ℂ)‖ ≤
      2 * s ^ 20 * Real.exp (2 * A0 / t) := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_eq_abs]
    have htail := abs_integral_gaussian_sub ha0 hL0
    have haL2 : a * L ^ 2 = A0 / s ^ 2 := by unfold a L t; field_simp <;> ring
    have haL : 1 / (a * L) ≤ 2 * s ^ 13 := by
      unfold a L t
      have h1 : 1 / (A0 / (s ^ 8) ^ 3 * s ^ 11) = s ^ 13 / A0 := by field_simp <;> ring
      rw [h1, div_le_iff₀ A0_pos]
      nlinarith [A0_gt, pow_pos hs0 13]
    have hexp_t : Real.exp (-a * L ^ 2) ≤ s ^ 40 := by
      rw [show -a * L ^ 2 = -(a * L ^ 2) by ring, haL2, show -(A0 / s ^ 2) = -A0 / s ^ 2 by ring]
      exact exp_A0_tail_le_s40 hs0 hs
    have hprod : Real.exp (-a * L ^ 2) / (a * L) ≤ 2 * s ^ 20 := by
      have hs33 : s ^ 53 ≤ s ^ 20 := by
        calc s ^ 53 = s ^ 20 * s ^ 33 := by ring
          _ ≤ s ^ 20 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hs0) (by linarith)) (by positivity)
          _ = s ^ 20 := mul_one _
      calc Real.exp (-a * L ^ 2) / (a * L) = Real.exp (-a * L ^ 2) * (1 / (a * L)) := by ring
        _ ≤ s ^ 40 * (2 * s ^ 13) := mul_le_mul hexp_t haL (by positivity) (by positivity)
        _ = 2 * s ^ 53 := by ring
        _ ≤ 2 * s ^ 20 := by linarith
    have hdiv : Real.exp (2 * A0 / t) / Real.sqrt 2 ≤ Real.exp (2 * A0 / t) :=
      div_le_self (le_of_lt (Real.exp_pos _)) (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
    calc (Real.exp (2 * A0 / t) / Real.sqrt 2) * |(∫ θ in (-L)..L, Real.exp (-a * θ ^ 2)) - Real.sqrt (Real.pi / a)|
        ≤ Real.exp (2 * A0 / t) * (2 * s ^ 20) := mul_le_mul hdiv (htail.trans hprod) (abs_nonneg _) (le_of_lt (Real.exp_pos _))
      _ = 2 * s ^ 20 * Real.exp (2 * A0 / t) := by ring
  -- Terms 3 & 4: outer arcs [-π, -L] and [L, π]
  have hT3 : ‖∫ θ in (-Real.pi)..(-L), f θ‖ ≤ 8 * s ^ 20 * Real.exp (2 * A0 / t) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * Real.exp (2 * A0 / t) * s ^ 40)
      (a := -Real.pi) (b := -L) (f := f) fun θ hθ => by
        rw [Set.uIoc_of_le (by linarith)] at hθ
        exact outer_arc_P_norm_le (θ := θ) hs0 hs
          (by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.2])
          (by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.1]) hn
    have hlen : |-L - -Real.pi| ≤ 4 := by rw [abs_of_nonneg (by linarith)]; linarith [Real.pi_lt_four]
    have hs40 : s ^ 40 ≤ s ^ 20 := by
      calc s ^ 40 = s ^ 20 * s ^ 20 := by ring
        _ ≤ s ^ 20 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hs0) (by linarith)) (by positivity)
        _ = s ^ 20 := mul_one _
    calc ‖∫ θ in (-Real.pi)..(-L), f θ‖ ≤ (2 * Real.exp (2 * A0 / t) * s ^ 40) * |-L - -Real.pi| := hb
      _ ≤ (2 * Real.exp (2 * A0 / t) * s ^ 20) * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs40 (by positivity)) hlen (abs_nonneg _) (by positivity)
      _ = 8 * s ^ 20 * Real.exp (2 * A0 / t) := by ring
  have hT4 : ‖∫ θ in L..Real.pi, f θ‖ ≤ 8 * s ^ 20 * Real.exp (2 * A0 / t) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * Real.exp (2 * A0 / t) * s ^ 40)
      (a := L) (b := Real.pi) (f := f) fun θ hθ => by
        rw [Set.uIoc_of_le hLpi] at hθ
        exact outer_arc_P_norm_le (θ := θ) hs0 hs
          (by rw [abs_of_pos (lt_trans hL0 hθ.1)]; exact le_of_lt hθ.1)
          (by rw [abs_of_pos (lt_trans hL0 hθ.1)]; exact hθ.2) hn
    have hlen : |Real.pi - L| ≤ 4 := by rw [abs_of_nonneg (by linarith)]; linarith [Real.pi_lt_four]
    have hs40 : s ^ 40 ≤ s ^ 20 := by
      calc s ^ 40 = s ^ 20 * s ^ 20 := by ring
        _ ≤ s ^ 20 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hs0) (by linarith)) (by positivity)
        _ = s ^ 20 := mul_one _
    calc ‖∫ θ in L..Real.pi, f θ‖ ≤ (2 * Real.exp (2 * A0 / t) * s ^ 40) * |Real.pi - L| := hb
      _ ≤ (2 * Real.exp (2 * A0 / t) * s ^ 20) * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs40 (by positivity)) hlen (abs_nonneg _) (by positivity)
      _ = 8 * s ^ 20 * Real.exp (2 * A0 / t) := by ring
  -- Combine with (2π)⁻¹ ≤ 1/6: 518 / 6 < 100 ≤ 200!
  have hsum : ‖(∫ θ in (-L)..L, (f θ - M_fn θ)) +
      ((((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) *
        (((∫ θ in (-L)..L, Real.exp (-a * θ ^ 2)) - Real.sqrt (Real.pi / a) : ℝ) : ℂ)) +
      (∫ θ in (-Real.pi)..(-L), f θ) +
      (∫ θ in L..Real.pi, f θ)‖ ≤ 520 * s ^ 20 * Real.exp (2 * A0 / t) := by
    have s1 := norm_add_le
      ((∫ θ in (-L)..L, (f θ - M_fn θ)) +
        ((((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) *
          (((∫ θ in (-L)..L, Real.exp (-a * θ ^ 2)) - Real.sqrt (Real.pi / a) : ℝ) : ℂ)) +
        (∫ θ in (-Real.pi)..(-L), f θ))
      (∫ θ in L..Real.pi, f θ)
    have s2 := norm_add_le
      ((∫ θ in (-L)..L, (f θ - M_fn θ)) +
        ((((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) *
          (((∫ θ in (-L)..L, Real.exp (-a * θ ^ 2)) - Real.sqrt (Real.pi / a) : ℝ) : ℂ)))
      (∫ θ in (-Real.pi)..(-L), f θ)
    have s3 := norm_add_le (∫ θ in (-L)..L, (f θ - M_fn θ))
      ((((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) *
        (((∫ θ in (-L)..L, Real.exp (-a * θ ^ 2)) - Real.sqrt (Real.pi / a) : ℝ) : ℂ))
    linarith only [s1, s2, s3, hT1, hT2, hT3, hT4, show 0 ≤ s ^ 20 * Real.exp (2 * A0 / t) by positivity,
      show 500 * s ^ 20 * Real.exp (2 * A0 / t) = 500 * (s ^ 20 * Real.exp (2 * A0 / t)) by ring,
      show 2 * s ^ 20 * Real.exp (2 * A0 / t) = 2 * (s ^ 20 * Real.exp (2 * A0 / t)) by ring,
      show 8 * s ^ 20 * Real.exp (2 * A0 / t) = 8 * (s ^ 20 * Real.exp (2 * A0 / t)) by ring,
      show 520 * s ^ 20 * Real.exp (2 * A0 / t) = 520 * (s ^ 20 * Real.exp (2 * A0 / t)) by ring]
  have h2pi : (2 * Real.pi)⁻¹ ≤ 1 / 6 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  calc (2 * Real.pi)⁻¹ * _ ≤ (1 / 6) * (520 * s ^ 20 * Real.exp (2 * A0 / t)) :=
        mul_le_mul h2pi hsum (norm_nonneg _) (by norm_num)
    _ ≤ 200 * s ^ 20 * Real.exp (2 * A0 / t) := by
        linarith [show 0 ≤ s ^ 20 * Real.exp (2 * A0 / t) by positivity,
          show (1 / 6) * (520 * s ^ 20 * Real.exp (2 * A0 / t)) = (520 / 6) * (s ^ 20 * Real.exp (2 * A0 / t)) by ring,
          show 200 * s ^ 20 * Real.exp (2 * A0 / t) = 200 * (s ^ 20 * Real.exp (2 * A0 / t)) by ring]

/-- Clean lower bound `(Spec.qodd n : ℝ) ≥ (1 / 32) * s^12 * exp (2 * A_0 / s^8)`. -/
theorem qodd_lower {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 10000000) {n : Nat} (hn : (n : ℝ) = A0 / (s ^ 8) ^ 2) :
    (1 / 32 : ℝ) * s ^ 12 * Real.exp (2 * A0 / s ^ 8) ≤ (Spec.qodd n : ℝ) := by
  have hq := qodd_asymp hs0 hs hn
  have habs := (abs_le.mp hq).1
  have hmain : (1 / 16 : ℝ) ≤ (1 / (2 * Real.pi * Real.sqrt 2)) * Real.sqrt (Real.pi / A0) := by
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (Real.pi / A0) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by rw [one_le_div A0_pos]; linarith [A0_lt, Real.pi_gt_three])
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hden : 2 * Real.pi * Real.sqrt 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos, Real.sqrt_nonneg 2]
    have h1 : (1 / 16 : ℝ) ≤ 1 / (2 * Real.pi * Real.sqrt 2) :=
      one_div_le_one_div_of_le (by positivity) hden
    nlinarith
  have hs8 : 200 * s ^ 8 ≤ 1 / 32 := by
    have h1 : s ^ 8 ≤ (1 / 10000000 : ℝ) ^ 8 := pow_le_pow_left₀ (le_of_lt hs0) hs 8
    have h2 : 200 * (1 / 10000000 : ℝ) ^ 8 ≤ 1 / 32 := by norm_num
    linarith
  have hpos : 0 ≤ s ^ 12 * Real.exp (2 * A0 / s ^ 8) := by positivity
  have h1 : (1 / 16 : ℝ) * s ^ 12 * Real.exp (2 * A0 / s ^ 8) ≤
      (1 / (2 * Real.pi * Real.sqrt 2)) * Real.sqrt (Real.pi / A0) * s ^ 12 * Real.exp (2 * A0 / s ^ 8) := by
    have := mul_le_mul_of_nonneg_right hmain hpos
    linarith [show (1 / 16 : ℝ) * (s ^ 12 * Real.exp (2 * A0 / s ^ 8)) = (1 / 16) * s ^ 12 * Real.exp (2 * A0 / s ^ 8) by ring,
      show (1 / (2 * Real.pi * Real.sqrt 2)) * Real.sqrt (Real.pi / A0) * (s ^ 12 * Real.exp (2 * A0 / s ^ 8)) =
        (1 / (2 * Real.pi * Real.sqrt 2)) * Real.sqrt (Real.pi / A0) * s ^ 12 * Real.exp (2 * A0 / s ^ 8) by ring]
  have h2 : 200 * s ^ 20 * Real.exp (2 * A0 / s ^ 8) ≤ (1 / 32 : ℝ) * s ^ 12 * Real.exp (2 * A0 / s ^ 8) := by
    have := mul_le_mul_of_nonneg_right hs8 hpos
    linarith [show 200 * s ^ 8 * (s ^ 12 * Real.exp (2 * A0 / s ^ 8)) = 200 * s ^ 20 * Real.exp (2 * A0 / s ^ 8) by ring,
      show (1 / 32 : ℝ) * (s ^ 12 * Real.exp (2 * A0 / s ^ 8)) = (1 / 32) * s ^ 12 * Real.exp (2 * A0 / s ^ 8) by ring]
  linarith

set_option maxHeartbeats 800000 in
/-- **Saddle-point asymptotic for `Q_1(n) / q(n)`**:
`|(Spec.Qsum n : ℝ) / (Spec.qodd n : ℝ) - (1 / t + 1 / 2 + 3 / π²)| ≤ 10^6 * s^4` (`s^4 = √t`). -/
theorem Qsum_ratio_asymp {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 10000000) {n : Nat} (hn : (n : ℝ) = A0 / (s ^ 8) ^ 2) :
    let t := s ^ 8
    |(Spec.Qsum n : ℝ) / (Spec.qodd n : ℝ) - (1 / t + 1 / 2 + 3 / Real.pi ^ 2)| ≤ 1000000 * s ^ 4 := by
  intro t
  have ht0 : 0 < t := pow_pos hs0 8
  have hq_lo := qodd_lower hs0 hs hn
  have hq_pos : (0 : ℝ) < (Spec.qodd n : ℝ) := by exact_mod_cast CompCAsympGF.qodd_pos n
  -- Suffices to bound |(Qsum n : ℝ) - (1/t + 1/2 + 3/π²) * (qodd n : ℝ)| ≤ 30000 * s^16 * exp(2A0/t)!
  suffices hdiff : |(Spec.Qsum n : ℝ) - (1 / t + 1 / 2 + 3 / Real.pi ^ 2) * (Spec.qodd n : ℝ)| ≤
      30000 * s ^ 16 * Real.exp (2 * A0 / t) by
    have hrew : (Spec.Qsum n : ℝ) / (Spec.qodd n : ℝ) - (1 / t + 1 / 2 + 3 / Real.pi ^ 2) =
        ((Spec.Qsum n : ℝ) - (1 / t + 1 / 2 + 3 / Real.pi ^ 2) * (Spec.qodd n : ℝ)) / (Spec.qodd n : ℝ) := by
      field_simp <;> ring
    rw [hrew, abs_div, abs_of_pos hq_pos]
    calc |(Spec.Qsum n : ℝ) - (1 / t + 1 / 2 + 3 / Real.pi ^ 2) * (Spec.qodd n : ℝ)| / (Spec.qodd n : ℝ)
        ≤ (30000 * s ^ 16 * Real.exp (2 * A0 / t)) / ((1 / 32) * s ^ 12 * Real.exp (2 * A0 / t)) :=
          div_le_div₀ (by positivity) hdiff (by positivity) hq_lo
      _ = 960000 * s ^ 4 := by field_simp <;> ring
      _ ≤ 1000000 * s ^ 4 := by nlinarith [pow_nonneg (le_of_lt hs0) 4]
  -- Split Qsum n - (1/t + 1/2 + 3/π²) * qodd n = (Qsum n - (1/t + 1/2) qodd n) - (3/π²) qodd n
  have hA0_pos : 0 < A0 := A0_pos
  set L := s ^ 11
  set a := A0 / t ^ 3
  have hL0 : 0 < L := pow_pos hs0 11
  have hLpi : L ≤ Real.pi := by
    have : s ^ 11 ≤ 1 := pow_le_one₀ (le_of_lt hs0) (by linarith); linarith [Real.pi_gt_three]
  have ha0 : 0 < a := by unfold a; positivity
  set fP : ℝ → ℂ := fun θ =>
    P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
      Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ)))
  set K_fn : ℝ → ℂ := fun θ =>
    1 / (1 - Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) - ((1 / t + 1 / 2 : ℝ) : ℂ)
  have hne_1e : ∀ θ : ℝ, (1 : ℂ) - Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)) ≠ 0 := by
    intro θ heq
    have h1 : Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)) = 1 := (sub_eq_zero.mp heq).symm
    have hnorm := congrArg norm h1
    rw [Complex.norm_exp, norm_one] at hnorm
    have hre : (-(t : ℂ) + Complex.I * (θ : ℂ)).re = -t := by simp
    rw [hre] at hnorm
    linarith [Real.exp_lt_one_iff.mpr (show -t < 0 by linarith)]
  have hP_cont : Continuous fP := (continuous_P_cplx_circle ht0).mul (by fun_prop)
  have hK_cont : Continuous K_fn :=
    (continuous_const.div (continuous_const.sub (by fun_prop)) hne_1e).sub continuous_const
  -- Express (Qsum n - (1/t + 1/2) * qodd n) as (2π)⁻¹ ∫_{-π}^π K_fn(θ) * fP(θ) dθ
  have hQsub : ((Spec.Qsum n : ℂ) - (((1 / t + 1 / 2 : ℝ) : ℂ)) * (Spec.qodd n : ℂ)) =
      ((2 * Real.pi : ℂ))⁻¹ * ∫ θ in (-Real.pi)..Real.pi, K_fn θ * fP θ := by
    have hP0 := continuous_P_cplx_circle ht0
    have hE0 : Continuous (fun θ : ℝ => Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ)))) := by fun_prop
    have hq0 : Continuous (fun θ : ℝ => Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) := by fun_prop
    have hint1 : IntervalIntegrable (fun θ : ℝ =>
        (P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) /
          (1 - Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)))) *
          Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ)))) volume (-Real.pi) Real.pi :=
      ((hP0.div (continuous_const.sub hq0) hne_1e).mul hE0).intervalIntegrable (-Real.pi) Real.pi
    have hint2 : IntervalIntegrable (fun θ : ℝ =>
        (((1 / t + 1 / 2 : ℝ) : ℂ)) *
          (P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
            Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ))))) volume (-Real.pi) Real.pi :=
      (continuous_const.mul (hP0.mul hE0)).intervalIntegrable (-Real.pi) Real.pi
    rw [Qsum_eq_integral ht0 n, qodd_eq_integral ht0 n,
      mul_left_comm (((1 / t + 1 / 2 : ℝ) : ℂ)) (((2 * Real.pi : ℂ))⁻¹),
      ← intervalIntegral.integral_const_mul (((1 / t + 1 / 2 : ℝ) : ℂ)), ← mul_sub,
      ← intervalIntegral.integral_sub hint1 hint2]
    congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
    unfold K_fn fP; ring
  -- Also express (3 / π²) * qodd n using qodd_asymp:
  -- (3 / π²) * qodd n = (1 / (2π√2)) * (3 / π²) * √(π/A0) * s^12 * exp(2A0/t) + O(s^20 * exp(2A0/t))
  -- Note 3 / π² = 1 / (4 A0) = (-1/(2A0) + 3/(4A0)) = (-1/t^3) * (1/(2a)) + (A0/t^6) * (3/(4a^2))!
  set G_fn : ℝ → ℂ := fun θ =>
    (((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) * (((Real.exp (-a * θ ^ 2) : ℝ) : ℂ))
  -- Main inner model: M_Q(θ) = G_fn(θ) * (I*θ/t^2 - θ^2/t^3 + A0*θ^4/t^6)
  set M_Q : ℝ → ℂ := fun θ =>
    G_fn θ * (Complex.I * ((θ / t ^ 2 : ℝ) : ℂ) - ((θ ^ 2 / t ^ 3 : ℝ) : ℂ) +
      ((A0 * θ ^ 4 / t ^ 6 : ℝ) : ℂ))
  -- Step A: Pointwise bound on ‖K_fn θ * fP θ - M_Q θ‖ for |θ| ≤ L = s^11
  have hK_pt : ∀ θ : ℝ, |θ| ≤ L →
      ‖K_fn θ * fP θ - M_Q θ‖ ≤
        (Real.exp (2 * A0 / t) / Real.sqrt 2) * Real.exp (-a * θ ^ 2) *
          (80 * |θ| / t + 3 * |θ| ^ 3 / t ^ 4 + 3 * |θ| ^ 5 / t ^ 7 +
            40 * |θ| ^ 7 / t ^ 10 + 6 * t) := by
    intro θ hθ
    set z : ℂ := (t : ℂ) - Complex.I * (θ : ℂ)
    have hθ_le_t : |θ| ≤ t := by
      calc |θ| ≤ s ^ 11 := hθ
        _ = s ^ 8 * s ^ 3 := by ring
        _ ≤ s ^ 8 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hs0) (by linarith)) (by positivity)
        _ = t := mul_one _
    have hz0 : z ≠ 0 := by intro h; have := congrArg Complex.re h; unfold z at this; simp at this; linarith
    have hzn : ‖z‖ ≤ 2 * t := by
      unfold z
      calc ‖(t : ℂ) - Complex.I * (θ : ℂ)‖ ≤ ‖(t : ℂ)‖ + ‖Complex.I * (θ : ℂ)‖ := norm_sub_le _ _
        _ = t + |θ| := by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0), norm_mul,
            Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 2 * t := by linarith
    have hzn14 : ‖z‖ ≤ 1 / 4 := by
      have : t ≤ 1 / 10 := by
        calc t = s ^ 8 := rfl
          _ ≤ (1 / 10000000 : ℝ) ^ 8 := pow_le_pow_left₀ (le_of_lt hs0) hs 8
          _ ≤ 1 / 10 := by norm_num
      linarith
    -- Decompose K_fn θ = (I*θ/t^2 - θ^2/t^3) + K_rem θ
    set K_lin : ℂ := Complex.I * ((θ / t ^ 2 : ℝ) : ℂ) - ((θ ^ 2 / t ^ 3 : ℝ) : ℂ)
    set K_rem : ℂ := K_fn θ - K_lin
    have hKrem : ‖K_rem‖ ≤ |θ| ^ 3 / t ^ 4 + 2 * t := by
      have h1sub := norm_one_div_one_sub_exp_taylor hz0 hzn14
      have hnegz : -(t : ℂ) + Complex.I * (θ : ℂ) = -z := by unfold z; ring
      have h1z : 1 / z - 1 / (t : ℂ) - K_lin =
          -Complex.I * (((θ ^ 3 / t ^ 4 : ℝ) : ℂ)) / (1 - Complex.I * ((θ / t : ℝ) : ℂ)) := by
        have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht0
        have hz0' : (t : ℂ) - Complex.I * (θ : ℂ) ≠ 0 := by
          intro h; have := congrArg Complex.re h; simp at this; linarith
        have h1iu_eq : (1 : ℂ) - Complex.I * ((θ / t : ℝ) : ℂ) = ((t : ℂ) - Complex.I * (θ : ℂ)) / (t : ℂ) := by
          push_cast
          rw [eq_div_iff htC, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ htC]
        unfold z K_lin
        rw [h1iu_eq]
        push_cast
        field_simp [htC, hz0']
        ring_nf
        rw [Complex.I_sq]
        ring
      have hKrew : K_rem = (1 / (1 - Complex.exp (-z)) - (1 / z + 1 / 2 + z / 12)) +
          z / 12 + (1 / z - 1 / (t : ℂ) - K_lin) := by
        unfold K_rem K_fn; rw [hnegz]; push_cast; ring
      rw [hKrew, h1z]
      have hden : 1 ≤ ‖(1 : ℂ) - Complex.I * ((θ / t : ℝ) : ℂ)‖ := by
        have hre : ((1 : ℂ) - Complex.I * ((θ / t : ℝ) : ℂ)).re = 1 := by simp
        rw [← hre]; exact Complex.re_le_norm _
      have hb3 : ‖-Complex.I * (((θ ^ 3 / t ^ 4 : ℝ) : ℂ)) / (1 - Complex.I * ((θ / t : ℝ) : ℂ))‖ ≤
          |θ| ^ 3 / t ^ 4 := by
        rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_div, abs_pow, abs_of_pos (pow_pos ht0 4)]
        exact div_le_self (by positivity) hden
      have hb2 : ‖z / 12‖ ≤ t / 6 := by
        rw [norm_div, Complex.norm_ofNat]; linarith
      have hb1 : 30 * ‖z‖ ^ 3 ≤ t := by
        have h3 : ‖z‖ ^ 3 ≤ (2 * t) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hzn 3
        have ht2 : 240 * t ^ 2 ≤ 1 := by
          have h1 : t ≤ (1 / 10000000 : ℝ) ^ 8 := pow_le_pow_left₀ (le_of_lt hs0) hs 8
          have h2 : t ^ 2 ≤ ((1 / 10000000 : ℝ) ^ 8) ^ 2 := pow_le_pow_left₀ (le_of_lt ht0) h1 2
          linarith only [h2, show (240 : ℝ) * ((1 / 10000000 : ℝ) ^ 8) ^ 2 ≤ 1 by norm_num]
        calc 30 * ‖z‖ ^ 3 ≤ 30 * (2 * t) ^ 3 := mul_le_mul_of_nonneg_left h3 (by norm_num)
          _ = (240 * t ^ 2) * t := by ring
          _ ≤ 1 * t := mul_le_mul_of_nonneg_right ht2 (le_of_lt ht0)
          _ = t := one_mul _
      have t1 := norm_add_le ((1 / (1 - Complex.exp (-z)) - (1 / z + 1 / 2 + z / 12)) + z / 12)
        (-Complex.I * (((θ ^ 3 / t ^ 4 : ℝ) : ℂ)) / (1 - Complex.I * ((θ / t : ℝ) : ℂ)))
      have t2 := norm_add_le (1 / (1 - Complex.exp (-z)) - (1 / z + 1 / 2 + z / 12)) (z / 12)
      linarith
    -- Decompose fP θ = G_fn θ * (1 - I*A0*θ^3/t^4) + F_err
    set F_mod : ℂ := G_fn θ * (1 - Complex.I * (((A0 / t ^ 4 * θ ^ 3 : ℝ) : ℂ)))
    set F_err : ℂ := fP θ - F_mod
    have hFerr : ‖F_err‖ ≤ (Real.exp (2 * A0 / t) / Real.sqrt 2) * Real.exp (-a * θ ^ 2) *
        (40 * t + θ ^ 4 / t ^ 5 + 20 * θ ^ 6 / t ^ 8) := inner_phase_approx hs0 hs hθ hn
    have hG_norm : ‖G_fn θ‖ = (Real.exp (2 * A0 / t) / Real.sqrt 2) * Real.exp (-a * θ ^ 2) := by
      unfold G_fn; rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hFmod_norm : ‖F_mod‖ ≤ 2 * ‖G_fn θ‖ := by
      unfold F_mod
      rw [norm_mul]
      have h1 : ‖(1 : ℂ) - Complex.I * (((A0 / t ^ 4 * θ ^ 3 : ℝ) : ℂ))‖ ≤ 2 := by
        have hcub : ‖Complex.I * (((A0 / t ^ 4 * θ ^ 3 : ℝ) : ℂ))‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_div, abs_of_pos A0_pos, abs_of_pos (pow_pos ht0 4), abs_pow]
          have hp : |θ| ^ 3 ≤ (s ^ 11) ^ 3 := pow_le_pow_left₀ (abs_nonneg θ) hθ 3
          calc A0 / t ^ 4 * |θ| ^ 3 ≤ 1 / (s ^ 8) ^ 4 * (s ^ 11) ^ 3 :=
                mul_le_mul (div_le_div_of_nonneg_right (le_of_lt A0_lt) (by positivity)) hp (by positivity) (by positivity)
            _ = s := by field_simp <;> ring
            _ ≤ 1 := by linarith
        exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
      exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg (G_fn θ))).trans (le_of_eq (mul_comm _ _))
    have hKlin_norm : ‖K_lin‖ ≤ |θ| / t ^ 2 + θ ^ 2 / t ^ 3 := by
      unfold K_lin
      calc ‖Complex.I * ((θ / t ^ 2 : ℝ) : ℂ) - ((θ ^ 2 / t ^ 3 : ℝ) : ℂ)‖
          ≤ ‖Complex.I * ((θ / t ^ 2 : ℝ) : ℂ)‖ + ‖((θ ^ 2 / t ^ 3 : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = |θ| / t ^ 2 + θ ^ 2 / t ^ 3 := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_div, abs_of_pos (pow_pos ht0 2)]
    -- Algebraic identity: K_fn * fP - M_Q = K_lin * F_err + K_rem * (F_mod + F_err) + G_fn * (I*A0*θ^5/t^7)
    have hident : K_fn θ * fP θ - M_Q θ =
        K_lin * F_err + K_rem * F_mod + K_rem * F_err +
          G_fn θ * (Complex.I * (((A0 * θ ^ 5 / t ^ 7 : ℝ) : ℂ))) := by
      have hKL_FM : K_lin * F_mod - M_Q θ = G_fn θ * (Complex.I * (((A0 * θ ^ 5 / t ^ 7 : ℝ) : ℂ))) := by
        unfold K_lin F_mod M_Q
        push_cast
        have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht0
        have h1 : ((θ : ℂ) / (t : ℂ) ^ 2) * ((A0 : ℂ) / (t : ℂ) ^ 4 * (θ : ℂ) ^ 3) =
            (A0 : ℂ) * (θ : ℂ) ^ 4 / (t : ℂ) ^ 6 := by field_simp <;> ring
        have h2 : ((θ : ℂ) ^ 2 / (t : ℂ) ^ 3) * ((A0 : ℂ) / (t : ℂ) ^ 4 * (θ : ℂ) ^ 3) =
            (A0 : ℂ) * (θ : ℂ) ^ 5 / (t : ℂ) ^ 7 := by field_simp <;> ring
        calc (Complex.I * ((θ : ℂ) / (t : ℂ) ^ 2) - (θ : ℂ) ^ 2 / (t : ℂ) ^ 3) *
              (G_fn θ * (1 - Complex.I * ((A0 : ℂ) / (t : ℂ) ^ 4 * (θ : ℂ) ^ 3))) -
              G_fn θ * (Complex.I * ((θ : ℂ) / (t : ℂ) ^ 2) - (θ : ℂ) ^ 2 / (t : ℂ) ^ 3 +
                (A0 : ℂ) * (θ : ℂ) ^ 4 / (t : ℂ) ^ 6)
            = G_fn θ * (-(Complex.I ^ 2) * (((θ : ℂ) / (t : ℂ) ^ 2) * ((A0 : ℂ) / (t : ℂ) ^ 4 * (θ : ℂ) ^ 3)) -
                (A0 : ℂ) * (θ : ℂ) ^ 4 / (t : ℂ) ^ 6 +
                Complex.I * (((θ : ℂ) ^ 2 / (t : ℂ) ^ 3) * ((A0 : ℂ) / (t : ℂ) ^ 4 * (θ : ℂ) ^ 3))) := by ring
          _ = G_fn θ * (-(-1) * ((A0 : ℂ) * (θ : ℂ) ^ 4 / (t : ℂ) ^ 6) -
                (A0 : ℂ) * (θ : ℂ) ^ 4 / (t : ℂ) ^ 6 +
                Complex.I * ((A0 : ℂ) * (θ : ℂ) ^ 5 / (t : ℂ) ^ 7)) := by rw [Complex.I_sq, h1, h2]
          _ = G_fn θ * (Complex.I * ((A0 : ℂ) * (θ : ℂ) ^ 5 / (t : ℂ) ^ 7)) := by ring
      unfold K_rem F_err
      linear_combination hKL_FM
    rw [hident]
    set G0 := (Real.exp (2 * A0 / t) / Real.sqrt 2) * Real.exp (-a * θ ^ 2)
    have hG0 : 0 ≤ G0 := by unfold G0; positivity
    have hθ_t_le : |θ| / t ≤ 1 := (div_le_one ht0).mpr hθ_le_t
    have hKlin_le : ‖K_lin‖ ≤ 2 * |θ| / t ^ 2 := by
      have h1 : θ ^ 2 / t ^ 3 ≤ |θ| / t ^ 2 := by
        rw [← sq_abs θ, sq]
        calc |θ| * |θ| / t ^ 3 = (|θ| / t ^ 2) * (|θ| / t) := by field_simp <;> ring
          _ ≤ (|θ| / t ^ 2) * 1 := mul_le_mul_of_nonneg_left hθ_t_le (by positivity)
          _ = |θ| / t ^ 2 := mul_one _
      linarith [show 2 * |θ| / t ^ 2 = 2 * (|θ| / t ^ 2) by ring]
    have hP1 : ‖K_lin * F_err‖ ≤ G0 * (80 * |θ| / t + 2 * |θ| ^ 5 / t ^ 7 + 40 * |θ| ^ 7 / t ^ 10) := by
      rw [norm_mul]
      have h1 : ‖K_lin‖ * ‖F_err‖ ≤ (2 * |θ| / t ^ 2) * (G0 * (40 * t + θ ^ 4 / t ^ 5 + 20 * θ ^ 6 / t ^ 8)) :=
        mul_le_mul hKlin_le hFerr (norm_nonneg _) (by positivity)
      have h4 : θ ^ 4 = |θ| ^ 4 := by
        rw [show (4 : Nat) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      have h6 : θ ^ 6 = |θ| ^ 6 := by
        rw [show (6 : Nat) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
      have heq : (2 * |θ| / t ^ 2) * (G0 * (40 * t + θ ^ 4 / t ^ 5 + 20 * θ ^ 6 / t ^ 8)) =
          G0 * (80 * |θ| / t + 2 * |θ| ^ 5 / t ^ 7 + 40 * |θ| ^ 7 / t ^ 10) := by
        rw [h4, h6]; field_simp <;> ring
      exact h1.trans (le_of_eq heq)
    have hP2 : ‖K_rem * F_mod‖ ≤ G0 * (2 * |θ| ^ 3 / t ^ 4 + 4 * t) := by
      rw [norm_mul]
      have h1 : ‖K_rem‖ * ‖F_mod‖ ≤ (|θ| ^ 3 / t ^ 4 + 2 * t) * (2 * G0) :=
        mul_le_mul hKrem (by rwa [hG_norm] at hFmod_norm) (norm_nonneg _) (by positivity)
      exact h1.trans (le_of_eq (by ring))
    have hFerr_le : ‖F_err‖ ≤ G0 := by
      have h1 : 40 * t + θ ^ 4 / t ^ 5 + 20 * θ ^ 6 / t ^ 8 ≤ 1 := by
        have ht_sm : 40 * t ≤ 1 / 4 := by
          have h1 : t ≤ (1 / 10000000 : ℝ) ^ 8 := pow_le_pow_left₀ (le_of_lt hs0) hs 8
          have h2 : 40 * (1 / 10000000 : ℝ) ^ 8 ≤ 1 / 4 := by norm_num
          linarith
        have h4_sm : θ ^ 4 / t ^ 5 ≤ 1 / 4 := by
          have hp : θ ^ 4 ≤ (s ^ 11) ^ 4 := by
            rw [show θ ^ 4 = |θ| ^ 4 by rw [show (4 : Nat) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
            exact pow_le_pow_left₀ (abs_nonneg θ) hθ 4
          calc θ ^ 4 / t ^ 5 ≤ (s ^ 11) ^ 4 / (s ^ 8) ^ 5 := div_le_div_of_nonneg_right hp (by positivity)
            _ = s ^ 4 := by field_simp <;> ring
            _ ≤ (1 / 10000000 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt hs0) hs 4
            _ ≤ 1 / 4 := by norm_num
        have h6_sm : 20 * θ ^ 6 / t ^ 8 ≤ 1 / 4 := by
          have hp : θ ^ 6 ≤ (s ^ 11) ^ 6 := by
            rw [show θ ^ 6 = |θ| ^ 6 by rw [show (6 : Nat) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]]
            exact pow_le_pow_left₀ (abs_nonneg θ) hθ 6
          calc 20 * θ ^ 6 / t ^ 8 ≤ 20 * (s ^ 11) ^ 6 / (s ^ 8) ^ 8 := by
                apply div_le_div_of_nonneg_right (by linarith) (by positivity)
            _ = 20 * s ^ 2 := by field_simp <;> ring
            _ ≤ 20 * (1 / 10000000 : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hs0) hs 2) (by norm_num)
            _ ≤ 1 / 4 := by norm_num
        linarith
      exact hFerr.trans ((mul_le_mul_of_nonneg_left h1 hG0).trans (le_of_eq (mul_one _)))
    have hP3 : ‖K_rem * F_err‖ ≤ G0 * (|θ| ^ 3 / t ^ 4 + 2 * t) := by
      rw [norm_mul]
      exact (mul_le_mul hKrem hFerr_le (norm_nonneg _) (by positivity)).trans (le_of_eq (mul_comm _ _))
    have hP4 : ‖G_fn θ * (Complex.I * (((A0 * θ ^ 5 / t ^ 7 : ℝ) : ℂ)))‖ ≤ G0 * (|θ| ^ 5 / t ^ 7) := by
      rw [norm_mul, hG_norm, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_mul, abs_of_pos A0_pos, abs_pow, abs_of_pos (pow_pos ht0 7)]
      apply mul_le_mul_of_nonneg_left _ hG0
      rw [show A0 * |θ| ^ 5 / t ^ 7 = A0 * (|θ| ^ 5 / t ^ 7) by ring]
      exact (mul_le_mul_of_nonneg_right (le_of_lt A0_lt) (by positivity)).trans (le_of_eq (one_mul _))
    have s1 := norm_add_le (K_lin * F_err + K_rem * F_mod + K_rem * F_err)
      (G_fn θ * (Complex.I * (((A0 * θ ^ 5 / t ^ 7 : ℝ) : ℂ))))
    have s2 := norm_add_le (K_lin * F_err + K_rem * F_mod) (K_rem * F_err)
    have s3 := norm_add_le (K_lin * F_err) (K_rem * F_mod)
    have hsum_eq :
        G0 * (80 * |θ| / t + 2 * |θ| ^ 5 / t ^ 7 + 40 * |θ| ^ 7 / t ^ 10) +
        G0 * (2 * |θ| ^ 3 / t ^ 4 + 4 * t) +
        G0 * (|θ| ^ 3 / t ^ 4 + 2 * t) +
        G0 * (|θ| ^ 5 / t ^ 7) =
        (Real.exp (2 * A0 / t) / Real.sqrt 2) * Real.exp (-a * θ ^ 2) *
          (80 * |θ| / t + 3 * |θ| ^ 3 / t ^ 4 + 3 * |θ| ^ 5 / t ^ 7 +
            40 * |θ| ^ 7 / t ^ 10 + 6 * t) := by
      unfold G0; ring
    linarith only [s1, s2, s3, hP1, hP2, hP3, hP4, hsum_eq]
  -- Useful shared bounds for Step B & C
  have hsqrt_a : Real.sqrt (Real.pi / a) = Real.sqrt (Real.pi / A0) * s ^ 12 := by
    unfold a t
    have h1 : Real.pi / (A0 / (s ^ 8) ^ 3) = (Real.pi / A0) * (s ^ 12) ^ 2 := by field_simp <;> ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hsqrt_le2 : Real.sqrt (Real.pi / A0) ≤ 2 := by
    have h1 : Real.pi / A0 ≤ 4 := by
      unfold A0
      have hpi : (3.1 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
      have : Real.pi / (Real.pi ^ 2 / 12) = 12 / Real.pi := by field_simp
      rw [this, div_le_iff₀ Real.pi_pos]; linarith
    calc Real.sqrt (Real.pi / A0) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h1
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqa_le2 : Real.sqrt (Real.pi / a) ≤ 2 * s ^ 12 := by
    rw [hsqrt_a]; nlinarith [pow_nonneg (le_of_lt hs0) 12]
  have ha_inv : 1 / a ≤ 2 * t ^ 3 := by
    unfold a; rw [one_div_div, div_le_iff₀ A0_pos]; nlinarith [A0_gt, pow_pos ht0 3]
  have ha_inv2 : 1 / a ^ 2 ≤ 4 * t ^ 6 := by
    have h := pow_le_pow_left₀ (by positivity) ha_inv 2
    calc 1 / a ^ 2 = (1 / a) ^ 2 := by field_simp
      _ ≤ (2 * t ^ 3) ^ 2 := h
      _ = 4 * t ^ 6 := by ring
  have ha_inv3 : 1 / a ^ 3 ≤ 8 * t ^ 9 := by
    have h := pow_le_pow_left₀ (by positivity) ha_inv 3
    calc 1 / a ^ 3 = (1 / a) ^ 3 := by field_simp
      _ ≤ (2 * t ^ 3) ^ 3 := h
      _ = 8 * t ^ 9 := by ring
  have ha_inv4 : 1 / a ^ 4 ≤ 16 * t ^ 12 := by
    have h := pow_le_pow_left₀ (by positivity) ha_inv 4
    calc 1 / a ^ 4 = (1 / a) ^ 4 := by field_simp
      _ ≤ (2 * t ^ 3) ^ 4 := h
      _ = 16 * t ^ 12 := by ring
  have hdiv_sqrt2 : Real.exp (2 * A0 / t) / Real.sqrt 2 ≤ Real.exp (2 * A0 / t) :=
    div_le_self (le_of_lt (Real.exp_pos _)) (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
  -- Step B: Inner remainder integral bound ‖∫_{-L}^L (K_fn * fP - M_Q)‖ ≤ 5000 * s^16 * exp(2 A0 / t)
  have hQ_T1 : ‖∫ θ in (-L)..L, (K_fn θ * fP θ - M_Q θ)‖ ≤ 5000 * s ^ 16 * Real.exp (2 * A0 / t) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun θ => K_fn θ * fP θ - M_Q θ) (by linarith : -L ≤ L)
    have hpt : ∀ θ ∈ Set.Icc (-L) L, ‖K_fn θ * fP θ - M_Q θ‖ ≤
        (Real.exp (2 * A0 / t) / Real.sqrt 2) * (
          (80 / t) * (|θ| ^ 1 * Real.exp (-a * θ ^ 2)) +
          (3 / t ^ 4) * (|θ| ^ 3 * Real.exp (-a * θ ^ 2)) +
          (3 / t ^ 7) * (|θ| ^ 5 * Real.exp (-a * θ ^ 2)) +
          (40 / t ^ 10) * (|θ| ^ 7 * Real.exp (-a * θ ^ 2)) +
          (6 * t) * Real.exp (-a * θ ^ 2)) := by
      intro θ hθ
      have hb := hK_pt θ (abs_le.mpr hθ)
      calc ‖K_fn θ * fP θ - M_Q θ‖
          ≤ (Real.exp (2 * A0 / t) / Real.sqrt 2) * Real.exp (-a * θ ^ 2) *
              (80 * |θ| / t + 3 * |θ| ^ 3 / t ^ 4 + 3 * |θ| ^ 5 / t ^ 7 +
                40 * |θ| ^ 7 / t ^ 10 + 6 * t) := hb
        _ = (Real.exp (2 * A0 / t) / Real.sqrt 2) * (
              (80 / t) * (|θ| ^ 1 * Real.exp (-a * θ ^ 2)) +
              (3 / t ^ 4) * (|θ| ^ 3 * Real.exp (-a * θ ^ 2)) +
              (3 / t ^ 7) * (|θ| ^ 5 * Real.exp (-a * θ ^ 2)) +
              (40 / t ^ 10) * (|θ| ^ 7 * Real.exp (-a * θ ^ 2)) +
              (6 * t) * Real.exp (-a * θ ^ 2)) := by ring
    have hi1 : IntervalIntegrable (fun θ : ℝ => (80 / t) * (|θ| ^ 1 * Real.exp (-a * θ ^ 2))) volume (-L) L :=
      (by fun_prop : Continuous _).intervalIntegrable (-L) L
    have hi2 : IntervalIntegrable (fun θ : ℝ => (3 / t ^ 4) * (|θ| ^ 3 * Real.exp (-a * θ ^ 2))) volume (-L) L :=
      (by fun_prop : Continuous _).intervalIntegrable (-L) L
    have hi3 : IntervalIntegrable (fun θ : ℝ => (3 / t ^ 7) * (|θ| ^ 5 * Real.exp (-a * θ ^ 2))) volume (-L) L :=
      (by fun_prop : Continuous _).intervalIntegrable (-L) L
    have hi4 : IntervalIntegrable (fun θ : ℝ => (40 / t ^ 10) * (|θ| ^ 7 * Real.exp (-a * θ ^ 2))) volume (-L) L :=
      (by fun_prop : Continuous _).intervalIntegrable (-L) L
    have hi5 : IntervalIntegrable (fun θ : ℝ => (6 * t) * Real.exp (-a * θ ^ 2)) volume (-L) L :=
      (by fun_prop : Continuous _).intervalIntegrable (-L) L
    have hM_cont : Continuous M_Q := by unfold M_Q G_fn; fun_prop
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      (((hK_cont.mul hP_cont).sub hM_cont).norm.intervalIntegrable (-L) L)
      (((((hi1.add hi2).add hi3).add hi4).add hi5).const_mul _) hpt
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (((hi1.add hi2).add hi3).add hi4) hi5,
      intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
      intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmono
    have hm0 : ∫ θ in (-L)..L, |θ| ^ 1 * Real.exp (-a * θ ^ 2) ≤ 1 / a := by
      have h := integral_gaussian_abs_odd_le 0 ha0 (le_of_lt hL0)
      rw [show 2 * 0 + 1 = 1 by rfl, show (0 : Nat).factorial = 1 by rfl, Nat.cast_one, pow_one a] at h
      exact h
    have hm1 : ∫ θ in (-L)..L, |θ| ^ 3 * Real.exp (-a * θ ^ 2) ≤ 1 / a ^ 2 := by
      have h := integral_gaussian_abs_odd_le 1 ha0 (le_of_lt hL0)
      rw [show 2 * 1 + 1 = 3 by rfl, show (1 : Nat).factorial = 1 by rfl, Nat.cast_one,
        show (1 : Nat) + 1 = 2 by rfl] at h
      exact h
    have hm2 : ∫ θ in (-L)..L, |θ| ^ 5 * Real.exp (-a * θ ^ 2) ≤ 2 / a ^ 3 := by
      have h := integral_gaussian_abs_odd_le 2 ha0 (le_of_lt hL0)
      rw [show 2 * 2 + 1 = 5 by rfl, show (2 : Nat).factorial = 2 by rfl, Nat.cast_ofNat,
        show (2 : Nat) + 1 = 3 by rfl] at h
      exact h
    have hm3 : ∫ θ in (-L)..L, |θ| ^ 7 * Real.exp (-a * θ ^ 2) ≤ 6 / a ^ 4 := by
      have h := integral_gaussian_abs_odd_le 3 ha0 (le_of_lt hL0)
      rw [show 2 * 3 + 1 = 7 by rfl, show (3 : Nat).factorial = 6 by rfl, Nat.cast_ofNat,
        show (3 : Nat) + 1 = 4 by rfl] at h
      exact h
    have hg0 := integral_gaussian_symm_le ha0 (le_of_lt hL0)
    have hb1 : (80 / t) * ∫ θ in (-L)..L, |θ| ^ 1 * Real.exp (-a * θ ^ 2) ≤ 160 * s ^ 16 := by
      have h' : ∫ θ in (-L)..L, |θ| ^ 1 * Real.exp (-a * θ ^ 2) ≤ 2 * t ^ 3 := hm0.trans ha_inv
      calc (80 / t) * ∫ θ in (-L)..L, |θ| ^ 1 * Real.exp (-a * θ ^ 2)
          ≤ (80 / t) * (2 * t ^ 3) := mul_le_mul_of_nonneg_left h' (by positivity)
        _ = 160 * s ^ 16 := by unfold t; field_simp <;> ring
    have hb2 : (3 / t ^ 4) * ∫ θ in (-L)..L, |θ| ^ 3 * Real.exp (-a * θ ^ 2) ≤ 12 * s ^ 16 := by
      have h' : ∫ θ in (-L)..L, |θ| ^ 3 * Real.exp (-a * θ ^ 2) ≤ 4 * t ^ 6 := hm1.trans ha_inv2
      calc (3 / t ^ 4) * ∫ θ in (-L)..L, |θ| ^ 3 * Real.exp (-a * θ ^ 2)
          ≤ (3 / t ^ 4) * (4 * t ^ 6) := mul_le_mul_of_nonneg_left h' (by positivity)
        _ = 12 * s ^ 16 := by unfold t; field_simp <;> ring
    have hb3 : (3 / t ^ 7) * ∫ θ in (-L)..L, |θ| ^ 5 * Real.exp (-a * θ ^ 2) ≤ 48 * s ^ 16 := by
      have h' : ∫ θ in (-L)..L, |θ| ^ 5 * Real.exp (-a * θ ^ 2) ≤ 16 * t ^ 9 := by
        have : 2 / a ^ 3 = 2 * (1 / a ^ 3) := by ring
        linarith
      calc (3 / t ^ 7) * ∫ θ in (-L)..L, |θ| ^ 5 * Real.exp (-a * θ ^ 2)
          ≤ (3 / t ^ 7) * (16 * t ^ 9) := mul_le_mul_of_nonneg_left h' (by positivity)
        _ = 48 * s ^ 16 := by unfold t; field_simp <;> ring
    have hb4 : (40 / t ^ 10) * ∫ θ in (-L)..L, |θ| ^ 7 * Real.exp (-a * θ ^ 2) ≤ 3840 * s ^ 16 := by
      have h' : ∫ θ in (-L)..L, |θ| ^ 7 * Real.exp (-a * θ ^ 2) ≤ 96 * t ^ 12 := by
        have : 6 / a ^ 4 = 6 * (1 / a ^ 4) := by ring
        linarith
      calc (40 / t ^ 10) * ∫ θ in (-L)..L, |θ| ^ 7 * Real.exp (-a * θ ^ 2)
          ≤ (40 / t ^ 10) * (96 * t ^ 12) := mul_le_mul_of_nonneg_left h' (by positivity)
        _ = 3840 * s ^ 16 := by unfold t; field_simp <;> ring
    have hb5 : (6 * t) * ∫ θ in (-L)..L, Real.exp (-a * θ ^ 2) ≤ 12 * s ^ 16 := by
      have hs20 : s ^ 20 ≤ s ^ 16 := by
        calc s ^ 20 = s ^ 16 * s ^ 4 := by ring
          _ ≤ s ^ 16 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hs0) (by linarith)) (by positivity)
          _ = s ^ 16 := mul_one _
      calc (6 * t) * ∫ θ in (-L)..L, Real.exp (-a * θ ^ 2)
          ≤ (6 * t) * (2 * s ^ 12) := mul_le_mul_of_nonneg_left (hg0.trans hsqa_le2) (by positivity)
        _ = 12 * s ^ 20 := by unfold t; ring
        _ ≤ 12 * s ^ 16 := by linarith
    have hsum_b :
        (80 / t) * (∫ θ in (-L)..L, |θ| ^ 1 * Real.exp (-a * θ ^ 2)) +
        (3 / t ^ 4) * (∫ θ in (-L)..L, |θ| ^ 3 * Real.exp (-a * θ ^ 2)) +
        (3 / t ^ 7) * (∫ θ in (-L)..L, |θ| ^ 5 * Real.exp (-a * θ ^ 2)) +
        (40 / t ^ 10) * (∫ θ in (-L)..L, |θ| ^ 7 * Real.exp (-a * θ ^ 2)) +
        (6 * t) * (∫ θ in (-L)..L, Real.exp (-a * θ ^ 2)) ≤ 5000 * s ^ 16 := by
      linarith [show 0 ≤ s ^ 16 by positivity]
    calc ‖∫ θ in (-L)..L, (K_fn θ * fP θ - M_Q θ)‖
        ≤ ∫ θ in (-L)..L, ‖K_fn θ * fP θ - M_Q θ‖ := h1
      _ ≤ (Real.exp (2 * A0 / t) / Real.sqrt 2) * (5000 * s ^ 16) :=
          hmono.trans (mul_le_mul_of_nonneg_left hsum_b (by positivity))
      _ ≤ Real.exp (2 * A0 / t) * (5000 * s ^ 16) :=
          mul_le_mul_of_nonneg_right hdiv_sqrt2 (by positivity)
      _ = 5000 * s ^ 16 * Real.exp (2 * A0 / t) := by ring
  -- Step C: Evaluate ∫_{-L}^L M_Q vs (3/π²) * (exp(2A0/t)/√2) * √(π/a)
  have hQ_T2 : ‖(∫ θ in (-L)..L, M_Q θ) -
      (((3 / Real.pi ^ 2 : ℝ) : ℂ)) * (((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) *
        ((Real.sqrt (Real.pi / a) : ℝ) : ℂ)‖ ≤ 10 * s ^ 16 * Real.exp (2 * A0 / t) := by
    have hM_split : ∀ θ : ℝ, M_Q θ =
        G_fn θ * (Complex.I * ((θ / t ^ 2 : ℝ) : ℂ)) +
        (((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) *
          (((-(1 / t ^ 3) * (θ ^ 2 * Real.exp (-a * θ ^ 2)) +
            (A0 / t ^ 6) * (θ ^ 4 * Real.exp (-a * θ ^ 2)) : ℝ) : ℂ)) := by
      intro θ; unfold M_Q G_fn; push_cast; ring
    simp_rw [hM_split]
    rw [intervalIntegral.integral_add
      ((by unfold G_fn; fun_prop : Continuous fun θ => G_fn θ * (Complex.I * ((θ / t ^ 2 : ℝ) : ℂ))).intervalIntegrable (-L) L)
      ((by fun_prop : Continuous fun θ : ℝ =>
        (((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) *
          (((-(1 / t ^ 3) * (θ ^ 2 * Real.exp (-a * θ ^ 2)) +
            (A0 / t ^ 6) * (θ ^ 4 * Real.exp (-a * θ ^ 2)) : ℝ) : ℂ))).intervalIntegrable (-L) L)]
    have hodd : ∫ θ in (-L)..L, G_fn θ * (Complex.I * ((θ / t ^ 2 : ℝ) : ℂ)) = 0 := by
      apply integral_odd_symm; intro θ; unfold G_fn; push_cast; rw [neg_sq]; ring
    rw [hodd, zero_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun θ : ℝ => -(1 / t ^ 3) * (θ ^ 2 * Real.exp (-a * θ ^ 2))).intervalIntegrable (-L) L)
        ((by fun_prop : Continuous fun θ : ℝ => (A0 / t ^ 6) * (θ ^ 4 * Real.exp (-a * θ ^ 2))).intervalIntegrable (-L) L),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    set I0 := ∫ θ in (-L)..L, Real.exp (-a * θ ^ 2)
    set I2 := ∫ θ in (-L)..L, θ ^ 2 * Real.exp (-a * θ ^ 2)
    set I4 := ∫ θ in (-L)..L, θ ^ 4 * Real.exp (-a * θ ^ 2)
    have hI2 := integral_gaussian_pow_even_succ 0 ha0 (L := L)
    simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, one_mul, pow_one] at hI2
    have hI4 := integral_gaussian_pow_even_succ 1 ha0 (L := L)
    simp only [Nat.cast_one, Nat.mul_one, Nat.reduceAdd] at hI4
    have hcomb : -(1 / t ^ 3) * I2 + (A0 / t ^ 6) * I4 - (3 / Real.pi ^ 2) * Real.sqrt (Real.pi / a) =
        (3 / Real.pi ^ 2) * (I0 - Real.sqrt (Real.pi / a)) -
          (L / (2 * A0)) * Real.exp (-a * L ^ 2) - (L ^ 3 / t ^ 3) * Real.exp (-a * L ^ 2) := by
      have ha_eq : a = A0 / t ^ 3 := rfl
      have hA0_eq : A0 = Real.pi ^ 2 / 12 := rfl
      have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have htne : t ≠ 0 := ne_of_gt ht0
      have hI2' : I2 = (1 / (2 * a)) * I0 - L * Real.exp (-a * L ^ 2) / a := hI2
      have hI4' : I4 = ((2 * 1 + 1) / (2 * a)) * I2 - L ^ 3 * Real.exp (-a * L ^ 2) / a := hI4
      rw [hI4', hI2', ha_eq, hA0_eq]
      field_simp <;> ring
    have hrewC :
        (((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) * (((-(1 / t ^ 3) * I2 + (A0 / t ^ 6) * I4 : ℝ) : ℂ)) -
        (((3 / Real.pi ^ 2 : ℝ) : ℂ)) * (((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) *
          ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) =
        (((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) *
          (((-(1 / t ^ 3) * I2 + (A0 / t ^ 6) * I4 - (3 / Real.pi ^ 2) * Real.sqrt (Real.pi / a) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hrewC, hcomb, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    have haL2 : a * L ^ 2 = A0 / s ^ 2 := by unfold a L t; field_simp <;> ring
    have hexp_t : Real.exp (-a * L ^ 2) ≤ s ^ 40 := by
      rw [show -a * L ^ 2 = -(a * L ^ 2) by ring, haL2, show -(A0 / s ^ 2) = -A0 / s ^ 2 by ring]
      exact exp_A0_tail_le_s40 hs0 hs
    have htail_I0 : |I0 - Real.sqrt (Real.pi / a)| ≤ 2 * s ^ 16 := by
      have ht1 := abs_integral_gaussian_sub ha0 hL0
      have haL : 1 / (a * L) ≤ 2 * s ^ 13 := by
        unfold a L t
        have h1 : 1 / (A0 / (s ^ 8) ^ 3 * s ^ 11) = s ^ 13 / A0 := by field_simp <;> ring
        rw [h1, div_le_iff₀ A0_pos]; nlinarith [A0_gt, pow_pos hs0 13]
      have hs53 : s ^ 53 ≤ s ^ 16 := by
        calc s ^ 53 = s ^ 16 * s ^ 37 := by ring
          _ ≤ s ^ 16 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hs0) (by linarith)) (by positivity)
          _ = s ^ 16 := mul_one _
      calc |I0 - Real.sqrt (Real.pi / a)| ≤ Real.exp (-a * L ^ 2) / (a * L) := ht1
        _ = Real.exp (-a * L ^ 2) * (1 / (a * L)) := by ring
        _ ≤ s ^ 40 * (2 * s ^ 13) := mul_le_mul hexp_t haL (by positivity) (by positivity)
        _ = 2 * s ^ 53 := by ring
        _ ≤ 2 * s ^ 16 := by linarith
    have h3pi : 3 / Real.pi ^ 2 ≤ 1 := by
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
      rw [div_le_one (by positivity)]; linarith only [hpi2]
    have hB1 : |(3 / Real.pi ^ 2) * (I0 - Real.sqrt (Real.pi / a))| ≤ 2 * s ^ 16 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 3 / Real.pi ^ 2)]
      calc (3 / Real.pi ^ 2) * |I0 - Real.sqrt (Real.pi / a)|
          ≤ 1 * (2 * s ^ 16) := mul_le_mul h3pi htail_I0 (abs_nonneg _) (by norm_num)
        _ = 2 * s ^ 16 := one_mul _
    have hB2 : |(L / (2 * A0)) * Real.exp (-a * L ^ 2)| ≤ s ^ 16 := by
      rw [abs_of_nonneg (by positivity)]
      have hLA : L / (2 * A0) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hL1 : L ≤ 1 := pow_le_one₀ (le_of_lt hs0) (by linarith)
        linarith [A0_gt]
      have hs40 : s ^ 40 ≤ s ^ 16 := by
        calc s ^ 40 = s ^ 16 * s ^ 24 := by ring
          _ ≤ s ^ 16 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hs0) (by linarith)) (by positivity)
          _ = s ^ 16 := mul_one _
      calc (L / (2 * A0)) * Real.exp (-a * L ^ 2) ≤ 1 * s ^ 40 :=
            mul_le_mul hLA hexp_t (le_of_lt (Real.exp_pos _)) (by norm_num)
        _ = s ^ 40 := one_mul _
        _ ≤ s ^ 16 := hs40
    have hB3 : |(L ^ 3 / t ^ 3) * Real.exp (-a * L ^ 2)| ≤ s ^ 16 := by
      rw [abs_of_nonneg (by positivity)]
      have hLt : L ^ 3 / t ^ 3 = s ^ 9 := by unfold L t; field_simp <;> ring
      rw [hLt]
      have hs9 : s ^ 9 ≤ 1 := pow_le_one₀ (le_of_lt hs0) (by linarith)
      have hs40 : s ^ 40 ≤ s ^ 16 := by
        calc s ^ 40 = s ^ 16 * s ^ 24 := by ring
          _ ≤ s ^ 16 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hs0) (by linarith)) (by positivity)
          _ = s ^ 16 := mul_one _
      calc s ^ 9 * Real.exp (-a * L ^ 2) ≤ 1 * s ^ 40 :=
            mul_le_mul hs9 hexp_t (le_of_lt (Real.exp_pos _)) (by norm_num)
        _ = s ^ 40 := one_mul _
        _ ≤ s ^ 16 := hs40
    have htot_abs : |(3 / Real.pi ^ 2) * (I0 - Real.sqrt (Real.pi / a)) -
        (L / (2 * A0)) * Real.exp (-a * L ^ 2) - (L ^ 3 / t ^ 3) * Real.exp (-a * L ^ 2)| ≤ 10 * s ^ 16 := by
      have s1 := abs_sub ((3 / Real.pi ^ 2) * (I0 - Real.sqrt (Real.pi / a)) -
        (L / (2 * A0)) * Real.exp (-a * L ^ 2)) ((L ^ 3 / t ^ 3) * Real.exp (-a * L ^ 2))
      have s2 := abs_sub ((3 / Real.pi ^ 2) * (I0 - Real.sqrt (Real.pi / a)))
        ((L / (2 * A0)) * Real.exp (-a * L ^ 2))
      linarith only [s1, s2, hB1, hB2, hB3, show 0 ≤ s ^ 16 by positivity]
    calc (Real.exp (2 * A0 / t) / Real.sqrt 2) * _
        ≤ Real.exp (2 * A0 / t) * (10 * s ^ 16) :=
          mul_le_mul hdiv_sqrt2 htot_abs (abs_nonneg _) (le_of_lt (Real.exp_pos _))
      _ = 10 * s ^ 16 * Real.exp (2 * A0 / t) := by ring
  -- Step D: Outer arcs [-π, -L] and [L, π]
  have hK_outer : ∀ θ : ℝ, ‖K_fn θ‖ ≤ 4 / t := by
    intro θ
    unfold K_fn
    have ht1 : t ≤ 1 := by
      calc t = s ^ 8 := rfl
        _ ≤ (1 / 10000000 : ℝ) ^ 8 := pow_le_pow_left₀ (le_of_lt hs0) hs 8
        _ ≤ 1 := by norm_num
    have hq_norm : ‖Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))‖ = Real.exp (-t) := by
      rw [Complex.norm_exp]; simp
    have h1q : t / 2 ≤ ‖(1 : ℂ) - Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)))
      rw [norm_one, hq_norm] at htri
      linarith [one_sub_exp_neg_ge_half ht0 ht1]
    have hinv : ‖(1 : ℂ) / (1 - Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)))‖ ≤ 2 / t := by
      rw [norm_div, norm_one]
      calc 1 / ‖(1 : ℂ) - Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))‖
          ≤ 1 / (t / 2) := one_div_le_one_div_of_le (by positivity) h1q
        _ = 2 / t := by field_simp
    have hconst : ‖((1 / t + 1 / 2 : ℝ) : ℂ)‖ ≤ 2 / t := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have : (1 / 2 : ℝ) ≤ 1 / t := by rw [div_le_div_iff₀ (by norm_num) ht0]; linarith
      linarith [show 2 / t = 2 * (1 / t) by ring]
    exact (norm_sub_le _ _).trans (by linarith [show 4 / t = 2 * (2 / t) by ring])
  have hQ_T3 : ‖∫ θ in (-Real.pi)..(-L), K_fn θ * fP θ‖ ≤ 32 * s ^ 16 * Real.exp (2 * A0 / t) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := 8 * Real.exp (2 * A0 / t) * s ^ 32)
      (a := -Real.pi) (b := -L) (f := fun θ => K_fn θ * fP θ) fun θ hθ => by
        rw [Set.uIoc_of_le (by linarith)] at hθ
        rw [norm_mul]
        have hP := outer_arc_P_norm_le (θ := θ) hs0 hs
          (by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.2])
          (by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.1]) hn
        calc ‖K_fn θ‖ * ‖fP θ‖ ≤ (4 / t) * (2 * Real.exp (2 * A0 / t) * s ^ 40) :=
              mul_le_mul (hK_outer θ) hP (norm_nonneg _) (by positivity)
          _ = 8 * Real.exp (2 * A0 / t) * s ^ 32 := by unfold t; field_simp <;> ring
    have hlen : |-L - -Real.pi| ≤ 4 := by rw [abs_of_nonneg (by linarith)]; linarith [Real.pi_lt_four]
    have hs32 : s ^ 32 ≤ s ^ 16 := by
      calc s ^ 32 = s ^ 16 * s ^ 16 := by ring
        _ ≤ s ^ 16 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hs0) (by linarith)) (by positivity)
        _ = s ^ 16 := mul_one _
    calc ‖∫ θ in (-Real.pi)..(-L), K_fn θ * fP θ‖
        ≤ (8 * Real.exp (2 * A0 / t) * s ^ 32) * |-L - -Real.pi| := hb
      _ ≤ (8 * Real.exp (2 * A0 / t) * s ^ 16) * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs32 (by positivity)) hlen (abs_nonneg _) (by positivity)
      _ = 32 * s ^ 16 * Real.exp (2 * A0 / t) := by ring
  have hQ_T4 : ‖∫ θ in L..Real.pi, K_fn θ * fP θ‖ ≤ 32 * s ^ 16 * Real.exp (2 * A0 / t) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := 8 * Real.exp (2 * A0 / t) * s ^ 32)
      (a := L) (b := Real.pi) (f := fun θ => K_fn θ * fP θ) fun θ hθ => by
        rw [Set.uIoc_of_le hLpi] at hθ
        rw [norm_mul]
        have hP := outer_arc_P_norm_le (θ := θ) hs0 hs
          (by rw [abs_of_pos (lt_trans hL0 hθ.1)]; exact le_of_lt hθ.1)
          (by rw [abs_of_pos (lt_trans hL0 hθ.1)]; exact hθ.2) hn
        calc ‖K_fn θ‖ * ‖fP θ‖ ≤ (4 / t) * (2 * Real.exp (2 * A0 / t) * s ^ 40) :=
              mul_le_mul (hK_outer θ) hP (norm_nonneg _) (by positivity)
          _ = 8 * Real.exp (2 * A0 / t) * s ^ 32 := by unfold t; field_simp <;> ring
    have hlen : |Real.pi - L| ≤ 4 := by rw [abs_of_nonneg (by linarith)]; linarith [Real.pi_lt_four]
    have hs32 : s ^ 32 ≤ s ^ 16 := by
      calc s ^ 32 = s ^ 16 * s ^ 16 := by ring
        _ ≤ s ^ 16 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hs0) (by linarith)) (by positivity)
        _ = s ^ 16 := mul_one _
    calc ‖∫ θ in L..Real.pi, K_fn θ * fP θ‖
        ≤ (8 * Real.exp (2 * A0 / t) * s ^ 32) * |Real.pi - L| := hb
      _ ≤ (8 * Real.exp (2 * A0 / t) * s ^ 16) * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs32 (by positivity)) hlen (abs_nonneg _) (by positivity)
      _ = 32 * s ^ 16 * Real.exp (2 * A0 / t) := by ring
  -- Step E: Combine with qodd_asymp for the (3 / π²) * q(n) term
  set mainR : ℝ := (1 / (2 * Real.pi * Real.sqrt 2)) * Real.sqrt (Real.pi / A0) * s ^ 12 * Real.exp (2 * A0 / t)
  have hmainC : (((3 / Real.pi ^ 2) * mainR : ℝ) : ℂ) =
      ((2 * Real.pi : ℂ))⁻¹ *
        ((((3 / Real.pi ^ 2 : ℝ) : ℂ)) * (((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) *
          ((Real.sqrt (Real.pi / a) : ℝ) : ℂ)) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt Real.pi_pos
    have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    unfold mainR; rw [hsqrt_a]; push_cast; field_simp <;> ring
  have hQ_part1 : |(Spec.Qsum n : ℝ) - (1 / t + 1 / 2) * (Spec.qodd n : ℝ) - (3 / Real.pi ^ 2) * mainR| ≤
      1000 * s ^ 16 * Real.exp (2 * A0 / t) := by
    have habs_norm : |(Spec.Qsum n : ℝ) - (1 / t + 1 / 2) * (Spec.qodd n : ℝ) - (3 / Real.pi ^ 2) * mainR| =
        ‖((Spec.Qsum n : ℂ) - (((1 / t + 1 / 2 : ℝ) : ℂ)) * (Spec.qodd n : ℂ)) -
          (((3 / Real.pi ^ 2) * mainR : ℝ) : ℂ)‖ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [habs_norm, hQsub, hmainC, integral_split_symm (f := fun θ => K_fn θ * fP θ) (le_of_lt hL0) hLpi (hK_cont.mul hP_cont)]
    have hM_cont : Continuous M_Q := by unfold M_Q G_fn; fun_prop
    have hregrp :
        ((2 * Real.pi : ℂ))⁻¹ *
          ((∫ θ in (-L)..L, K_fn θ * fP θ) + (∫ θ in (-Real.pi)..(-L), K_fn θ * fP θ) +
            (∫ θ in L..Real.pi, K_fn θ * fP θ)) -
        ((2 * Real.pi : ℂ))⁻¹ *
          ((((3 / Real.pi ^ 2 : ℝ) : ℂ)) * (((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) *
            ((Real.sqrt (Real.pi / a) : ℝ) : ℂ)) =
        ((2 * Real.pi : ℂ))⁻¹ * (
          (∫ θ in (-L)..L, (K_fn θ * fP θ - M_Q θ)) +
          ((∫ θ in (-L)..L, M_Q θ) -
            (((3 / Real.pi ^ 2 : ℝ) : ℂ)) * (((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) *
              ((Real.sqrt (Real.pi / a) : ℝ) : ℂ)) +
          (∫ θ in (-Real.pi)..(-L), K_fn θ * fP θ) +
          (∫ θ in L..Real.pi, K_fn θ * fP θ)) := by
      rw [intervalIntegral.integral_sub (f := fun θ => K_fn θ * fP θ)
        ((hK_cont.mul hP_cont).intervalIntegrable (μ := volume) (-L) L)
        (hM_cont.intervalIntegrable (μ := volume) (-L) L)]
      ring
    rw [hregrp, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
    have hsum : ‖(∫ θ in (-L)..L, (K_fn θ * fP θ - M_Q θ)) +
        ((∫ θ in (-L)..L, M_Q θ) -
          (((3 / Real.pi ^ 2 : ℝ) : ℂ)) * (((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) *
            ((Real.sqrt (Real.pi / a) : ℝ) : ℂ)) +
        (∫ θ in (-Real.pi)..(-L), K_fn θ * fP θ) +
        (∫ θ in L..Real.pi, K_fn θ * fP θ)‖ ≤ 5100 * s ^ 16 * Real.exp (2 * A0 / t) := by
      have s1 := norm_add_le
        ((∫ θ in (-L)..L, (K_fn θ * fP θ - M_Q θ)) +
          ((∫ θ in (-L)..L, M_Q θ) -
            (((3 / Real.pi ^ 2 : ℝ) : ℂ)) * (((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) *
              ((Real.sqrt (Real.pi / a) : ℝ) : ℂ)) +
          (∫ θ in (-Real.pi)..(-L), K_fn θ * fP θ))
        (∫ θ in L..Real.pi, K_fn θ * fP θ)
      have s2 := norm_add_le
        ((∫ θ in (-L)..L, (K_fn θ * fP θ - M_Q θ)) +
          ((∫ θ in (-L)..L, M_Q θ) -
            (((3 / Real.pi ^ 2 : ℝ) : ℂ)) * (((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) *
              ((Real.sqrt (Real.pi / a) : ℝ) : ℂ)))
        (∫ θ in (-Real.pi)..(-L), K_fn θ * fP θ)
      have s3 := norm_add_le
        (∫ θ in (-L)..L, (K_fn θ * fP θ - M_Q θ))
        ((∫ θ in (-L)..L, M_Q θ) -
          (((3 / Real.pi ^ 2 : ℝ) : ℂ)) * (((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) *
            ((Real.sqrt (Real.pi / a) : ℝ) : ℂ))
      linarith only [s1, s2, s3, hQ_T1, hQ_T2, hQ_T3, hQ_T4, show 0 ≤ s ^ 16 * Real.exp (2 * A0 / t) by positivity,
        show 5000 * s ^ 16 * Real.exp (2 * A0 / t) = 5000 * (s ^ 16 * Real.exp (2 * A0 / t)) by ring,
        show 10 * s ^ 16 * Real.exp (2 * A0 / t) = 10 * (s ^ 16 * Real.exp (2 * A0 / t)) by ring,
        show 32 * s ^ 16 * Real.exp (2 * A0 / t) = 32 * (s ^ 16 * Real.exp (2 * A0 / t)) by ring,
        show 5100 * s ^ 16 * Real.exp (2 * A0 / t) = 5100 * (s ^ 16 * Real.exp (2 * A0 / t)) by ring]
    have h2pi : (2 * Real.pi)⁻¹ ≤ 1 / 6 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
    calc (2 * Real.pi)⁻¹ * _ ≤ (1 / 6) * (5100 * s ^ 16 * Real.exp (2 * A0 / t)) :=
          mul_le_mul h2pi hsum (norm_nonneg _) (by norm_num)
      _ ≤ 1000 * s ^ 16 * Real.exp (2 * A0 / t) := by
          linarith [show 0 ≤ s ^ 16 * Real.exp (2 * A0 / t) by positivity,
            show (1 / 6) * (5100 * s ^ 16 * Real.exp (2 * A0 / t)) = 850 * (s ^ 16 * Real.exp (2 * A0 / t)) by ring,
            show 1000 * s ^ 16 * Real.exp (2 * A0 / t) = 1000 * (s ^ 16 * Real.exp (2 * A0 / t)) by ring]
  have hQ_part2 : |(3 / Real.pi ^ 2) * (mainR - (Spec.qodd n : ℝ))| ≤ 200 * s ^ 16 * Real.exp (2 * A0 / t) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 3 / Real.pi ^ 2), abs_sub_comm]
    have h3pi : 3 / Real.pi ^ 2 ≤ 1 := by
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
      rw [div_le_one (by positivity)]; linarith only [hpi2]
    have hqa := qodd_asymp hs0 hs hn
    have hs20 : s ^ 20 ≤ s ^ 16 := by
      calc s ^ 20 = s ^ 16 * s ^ 4 := by ring
        _ ≤ s ^ 16 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hs0) (by linarith)) (by positivity)
        _ = s ^ 16 := mul_one _
    calc (3 / Real.pi ^ 2) * |(Spec.qodd n : ℝ) - mainR|
        ≤ 1 * (200 * s ^ 20 * Real.exp (2 * A0 / t)) := mul_le_mul h3pi hqa (abs_nonneg _) (by norm_num)
      _ = 200 * s ^ 20 * Real.exp (2 * A0 / t) := one_mul _
      _ ≤ 200 * s ^ 16 * Real.exp (2 * A0 / t) :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Real.exp_pos _))
  have htot_eq : (Spec.Qsum n : ℝ) - (1 / t + 1 / 2 + 3 / Real.pi ^ 2) * (Spec.qodd n : ℝ) =
      ((Spec.Qsum n : ℝ) - (1 / t + 1 / 2) * (Spec.qodd n : ℝ) - (3 / Real.pi ^ 2) * mainR) +
      (3 / Real.pi ^ 2) * (mainR - (Spec.qodd n : ℝ)) := by ring
  rw [htot_eq]
  have htri := abs_add_le
    ((Spec.Qsum n : ℝ) - (1 / t + 1 / 2) * (Spec.qodd n : ℝ) - (3 / Real.pi ^ 2) * mainR)
    ((3 / Real.pi ^ 2) * (mainR - (Spec.qodd n : ℝ)))
  linarith [show 0 ≤ s ^ 16 * Real.exp (2 * A0 / t) by positivity,
    show 1000 * s ^ 16 * Real.exp (2 * A0 / t) = 1000 * (s ^ 16 * Real.exp (2 * A0 / t)) by ring,
    show 200 * s ^ 16 * Real.exp (2 * A0 / t) = 200 * (s ^ 16 * Real.exp (2 * A0 / t)) by ring,
    show 30000 * s ^ 16 * Real.exp (2 * A0 / t) = 30000 * (s ^ 16 * Real.exp (2 * A0 / t)) by ring]

set_option maxHeartbeats 800000 in
/-- **Saddle-point asymptotic for `(q(n) - q(n - 1)) / q(n)`**:
`|((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ)) / (Spec.qodd n : ℝ) - t| ≤ 10^6 * t^2`. -/
theorem qdiff_ratio_asymp {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 10000000) {n : Nat}
    (hn : (n : ℝ) = A0 / (s ^ 8) ^ 2) :
    let t := s ^ 8
    |((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ)) / (Spec.qodd n : ℝ) - t| ≤ 1000000 * t ^ 2 := by
  intro t
  have ht0 : 0 < t := pow_pos hs0 8
  have ht1 : t ≤ 1 / 10 := by
    calc t = s ^ 8 := rfl
      _ ≤ (1 / 10000000 : ℝ) ^ 8 := pow_le_pow_left₀ (le_of_lt hs0) hs 8
      _ ≤ 1 / 10 := by norm_num
  have hn1 : 1 ≤ n := by
    have hgt : (1 : ℝ) ≤ (n : ℝ) := by
      rw [hn, one_le_div (by positivity)]
      have h1 : t ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt ht0) ht1 2
      have h2 : (1 / 10 : ℝ) ^ 2 ≤ 1 / 2 := by norm_num
      linarith [A0_gt]
    exact_mod_cast hgt
  have hq_lo := qodd_lower hs0 hs hn
  have hq_pos : (0 : ℝ) < (Spec.qodd n : ℝ) := by exact_mod_cast CompCAsympGF.qodd_pos n
  suffices hdiff : |((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ)) - t * (Spec.qodd n : ℝ)| ≤
      30000 * s ^ 28 * Real.exp (2 * A0 / t) by
    have hrew : ((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ)) / (Spec.qodd n : ℝ) - t =
        (((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ)) - t * (Spec.qodd n : ℝ)) / (Spec.qodd n : ℝ) := by
      field_simp <;> ring
    rw [hrew, abs_div, abs_of_pos hq_pos]
    calc |((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ)) - t * (Spec.qodd n : ℝ)| / (Spec.qodd n : ℝ)
        ≤ (30000 * s ^ 28 * Real.exp (2 * A0 / t)) / ((1 / 32) * s ^ 12 * Real.exp (2 * A0 / t)) :=
          div_le_div₀ (by positivity) hdiff (by positivity) hq_lo
      _ = 960000 * t ^ 2 := by unfold t; field_simp <;> ring
      _ ≤ 1000000 * t ^ 2 := by nlinarith [pow_nonneg (le_of_lt ht0) 2]
  have hA0_pos : 0 < A0 := A0_pos
  set L := s ^ 11
  set a := A0 / t ^ 3
  have hL0 : 0 < L := pow_pos hs0 11
  have hLpi : L ≤ Real.pi := by
    have : s ^ 11 ≤ 1 := pow_le_one₀ (le_of_lt hs0) (by linarith); linarith [Real.pi_gt_three]
  have ha0 : 0 < a := by unfold a; positivity
  set fP : ℝ → ℂ := fun θ =>
    P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
      Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ)))
  set K_d : ℝ → ℂ := fun θ =>
    (1 - Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) - (t : ℂ)
  set G_fn : ℝ → ℂ := fun θ =>
    (((Real.exp (2 * A0 / t) / Real.sqrt 2 : ℝ) : ℂ)) * (((Real.exp (-a * θ ^ 2) : ℝ) : ℂ))
  set M_d : ℝ → ℂ := fun θ => (-Complex.I * (θ : ℂ)) * G_fn θ
  have hP_cont : Continuous fP := (continuous_P_cplx_circle ht0).mul (by fun_prop)
  have hKd_cont : Continuous K_d := by unfold K_d; fun_prop
  have hMd_cont : Continuous M_d := by unfold M_d G_fn; fun_prop
  have hsub_int : (((Spec.qodd n : ℂ) - (Spec.qodd (n - 1) : ℂ)) - (t : ℂ) * (Spec.qodd n : ℂ)) =
      ((2 * Real.pi : ℂ))⁻¹ * ∫ θ in (-Real.pi)..Real.pi, K_d θ * fP θ := by
    have hP0 := continuous_P_cplx_circle ht0
    have hE0 : Continuous (fun θ : ℝ => Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ)))) := by fun_prop
    have hq0 : Continuous (fun θ : ℝ => Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) := by fun_prop
    have hint1 : IntervalIntegrable (fun θ : ℝ =>
        (P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
          (1 - Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)))) *
          Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ)))) volume (-Real.pi) Real.pi :=
      ((hP0.mul (continuous_const.sub hq0)).mul hE0).intervalIntegrable (-Real.pi) Real.pi
    have hint2 : IntervalIntegrable (fun θ : ℝ =>
        (t : ℂ) *
          (P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
            Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ))))) volume (-Real.pi) Real.pi :=
      (continuous_const.mul (hP0.mul hE0)).intervalIntegrable (-Real.pi) Real.pi
    rw [qdiff_eq_integral ht0 hn1, qodd_eq_integral ht0 n,
      mul_left_comm (t : ℂ) (((2 * Real.pi : ℂ))⁻¹),
      ← intervalIntegral.integral_const_mul (t : ℂ), ← mul_sub,
      ← intervalIntegral.integral_sub hint1 hint2]
    congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
    unfold K_d fP; ring
  have hMd_zero : ∫ θ in (-L)..L, M_d θ = 0 := by
    apply integral_odd_symm; intro θ; unfold M_d G_fn; push_cast; rw [neg_sq]; ring
  -- Inner-arc bound on ‖K_d θ * fP θ - M_d θ‖ for |θ| ≤ L
  have hD_T1 : ‖∫ θ in (-L)..L, (K_d θ * fP θ - M_d θ)‖ ≤ 500 * s ^ 28 * Real.exp (2 * A0 / t) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun θ => K_d θ * fP θ - M_d θ) (by linarith : -L ≤ L)
    have hpt : ∀ θ ∈ Set.Icc (-L) L, ‖K_d θ * fP θ - M_d θ‖ ≤
        (Real.exp (2 * A0 / t) / Real.sqrt 2) * (
          (40 * t) * (|θ| ^ 1 * Real.exp (-a * θ ^ 2)) +
          (3 / t ^ 4) * (θ ^ 4 * Real.exp (-a * θ ^ 2)) +
          (24 * t ^ 2) * Real.exp (-a * θ ^ 2)) := by
      intro θ hθ
      have hθabs : |θ| ≤ s ^ 11 := abs_le.mpr hθ
      have hθ_le_t : |θ| ≤ t := by
        calc |θ| ≤ s ^ 11 := hθabs
          _ = s ^ 8 * s ^ 3 := by ring
          _ ≤ s ^ 8 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hs0) (by linarith)) (by positivity)
          _ = t := mul_one _
      set z : ℂ := (t : ℂ) - Complex.I * (θ : ℂ)
      have hzn : ‖z‖ ≤ 2 * t := by
        unfold z
        calc ‖(t : ℂ) - Complex.I * (θ : ℂ)‖ ≤ ‖(t : ℂ)‖ + ‖Complex.I * (θ : ℂ)‖ := norm_sub_le _ _
          _ = t + |θ| := by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0), norm_mul,
              Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 2 * t := by linarith
      have hnegz : -(t : ℂ) + Complex.I * (θ : ℂ) = -z := by unfold z; ring
      have hexp_rem : ‖Complex.exp (-z) - 1 - (-z)‖ ≤ 12 * t ^ 2 := by
        have hnz : ‖-z‖ ≤ 1 := by rw [norm_neg]; linarith
        have hb := norm_exp_sub_linear_le hnz
        rw [norm_neg] at hb
        have hsq : ‖z‖ ^ 2 ≤ (2 * t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzn 2
        nlinarith
      have hident : K_d θ * fP θ - M_d θ =
          (-Complex.I * (θ : ℂ)) * (fP θ - G_fn θ) - (Complex.exp (-z) - 1 - (-z)) * fP θ := by
        unfold K_d M_d; rw [hnegz]; unfold z; ring
      rw [hident]
      set G0 := (Real.exp (2 * A0 / t) / Real.sqrt 2) * Real.exp (-a * θ ^ 2)
      have hG0 : 0 ≤ G0 := by unfold G0; positivity
      have hG_norm : ‖G_fn θ‖ = G0 := by
        unfold G_fn G0; rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hcoarse : ‖fP θ - G_fn θ‖ ≤ G0 * (40 * t + 3 * |θ| ^ 3 / t ^ 4) :=
        inner_phase_coarse hs0 hs hθabs hn
      have hfP_le : ‖fP θ‖ ≤ 2 * G0 := by
        have hsm : 40 * t + 3 * |θ| ^ 3 / t ^ 4 ≤ 1 := by
          have ht_sm : 40 * t ≤ 1 / 2 := by
            have h1 : t ≤ (1 / 10000000 : ℝ) ^ 8 := pow_le_pow_left₀ (le_of_lt hs0) hs 8
            have h2 : 40 * (1 / 10000000 : ℝ) ^ 8 ≤ 1 / 2 := by norm_num
            linarith
          have h3_sm : 3 * |θ| ^ 3 / t ^ 4 ≤ 1 / 2 := by
            have hp : |θ| ^ 3 ≤ (s ^ 11) ^ 3 := pow_le_pow_left₀ (abs_nonneg θ) hθabs 3
            calc 3 * |θ| ^ 3 / t ^ 4 ≤ 3 * (s ^ 11) ^ 3 / (s ^ 8) ^ 4 :=
                  div_le_div_of_nonneg_right (by linarith) (by positivity)
              _ = 3 * s := by field_simp <;> ring
              _ ≤ 1 / 2 := by linarith
          linarith
        have htri : ‖fP θ‖ ≤ ‖fP θ - G_fn θ‖ + ‖G_fn θ‖ := by
          have h := norm_add_le (fP θ - G_fn θ) (G_fn θ)
          rwa [sub_add_cancel] at h
        rw [hG_norm] at htri
        have hmul := mul_le_mul_of_nonneg_left hsm hG0
        linarith
      have hP1 : ‖(-Complex.I * (θ : ℂ)) * (fP θ - G_fn θ)‖ ≤ G0 * (40 * t * |θ| ^ 1 + 3 / t ^ 4 * θ ^ 4) := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 := mul_le_mul_of_nonneg_left hcoarse (abs_nonneg θ)
        have h4 : θ ^ 4 = |θ| ^ 4 := by
          rw [show (4 : Nat) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        have heq : |θ| * (G0 * (40 * t + 3 * |θ| ^ 3 / t ^ 4)) =
            G0 * (40 * t * |θ| ^ 1 + 3 / t ^ 4 * θ ^ 4) := by
          rw [h4]; field_simp <;> ring
        linarith
      have hP2 : ‖(Complex.exp (-z) - 1 - (-z)) * fP θ‖ ≤ G0 * (24 * t ^ 2) := by
        rw [norm_mul]
        exact (mul_le_mul hexp_rem hfP_le (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
      have htri := norm_sub_le ((-Complex.I * (θ : ℂ)) * (fP θ - G_fn θ))
        ((Complex.exp (-z) - 1 - (-z)) * fP θ)
      have heq : G0 * (40 * t * |θ| ^ 1 + 3 / t ^ 4 * θ ^ 4) + G0 * (24 * t ^ 2) =
          (Real.exp (2 * A0 / t) / Real.sqrt 2) * (
            (40 * t) * (|θ| ^ 1 * Real.exp (-a * θ ^ 2)) +
            (3 / t ^ 4) * (θ ^ 4 * Real.exp (-a * θ ^ 2)) +
            (24 * t ^ 2) * Real.exp (-a * θ ^ 2)) := by
        unfold G0; ring
      linarith
    have hi1 : IntervalIntegrable (fun θ : ℝ => (40 * t) * (|θ| ^ 1 * Real.exp (-a * θ ^ 2))) volume (-L) L :=
      (by fun_prop : Continuous _).intervalIntegrable (-L) L
    have hi2 : IntervalIntegrable (fun θ : ℝ => (3 / t ^ 4) * (θ ^ 4 * Real.exp (-a * θ ^ 2))) volume (-L) L :=
      (by fun_prop : Continuous _).intervalIntegrable (-L) L
    have hi3 : IntervalIntegrable (fun θ : ℝ => (24 * t ^ 2) * Real.exp (-a * θ ^ 2)) volume (-L) L :=
      (by fun_prop : Continuous _).intervalIntegrable (-L) L
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      (((hKd_cont.mul hP_cont).sub hMd_cont).norm.intervalIntegrable (-L) L)
      (((hi1.add hi2).add hi3).const_mul _) hpt
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hsqrt_a : Real.sqrt (Real.pi / a) = Real.sqrt (Real.pi / A0) * s ^ 12 := by
      unfold a t
      have h1 : Real.pi / (A0 / (s ^ 8) ^ 3) = (Real.pi / A0) * (s ^ 12) ^ 2 := by field_simp <;> ring
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hsqrt_le2 : Real.sqrt (Real.pi / A0) ≤ 2 := by
      have h1 : Real.pi / A0 ≤ 4 := by
        unfold A0
        have hpi : (3.1 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
        have : Real.pi / (Real.pi ^ 2 / 12) = 12 / Real.pi := by field_simp
        rw [this, div_le_iff₀ Real.pi_pos]; linarith
      calc Real.sqrt (Real.pi / A0) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h1
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqa_le2 : Real.sqrt (Real.pi / a) ≤ 2 * s ^ 12 := by
      rw [hsqrt_a]; nlinarith [pow_nonneg (le_of_lt hs0) 12]
    have ha_inv : 1 / a ≤ 2 * t ^ 3 := by
      unfold a; rw [one_div_div, div_le_iff₀ A0_pos]; nlinarith [A0_gt, pow_pos ht0 3]
    have ha_inv2 : 1 / a ^ 2 ≤ 4 * t ^ 6 := by
      have h := pow_le_pow_left₀ (by positivity) ha_inv 2
      calc 1 / a ^ 2 = (1 / a) ^ 2 := by field_simp
        _ ≤ (2 * t ^ 3) ^ 2 := h
        _ = 4 * t ^ 6 := by ring
    have hm0 : ∫ θ in (-L)..L, |θ| ^ 1 * Real.exp (-a * θ ^ 2) ≤ 1 / a := by
      have h := integral_gaussian_abs_odd_le 0 ha0 (le_of_lt hL0)
      rw [show 2 * 0 + 1 = 1 by rfl, show (0 : Nat).factorial = 1 by rfl, Nat.cast_one, pow_one a] at h
      exact h
    have hg4 := integral_gaussian_pow4_le ha0 (le_of_lt hL0)
    have hg0 := integral_gaussian_symm_le ha0 (le_of_lt hL0)
    have hb1 : (40 * t) * ∫ θ in (-L)..L, |θ| ^ 1 * Real.exp (-a * θ ^ 2) ≤ 80 * s ^ 28 := by
      have h' : ∫ θ in (-L)..L, |θ| ^ 1 * Real.exp (-a * θ ^ 2) ≤ 2 * t ^ 3 := hm0.trans ha_inv
      have hs32 : s ^ 32 ≤ s ^ 28 := by
        calc s ^ 32 = s ^ 28 * s ^ 4 := by ring
          _ ≤ s ^ 28 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hs0) (by linarith)) (by positivity)
          _ = s ^ 28 := mul_one _
      calc (40 * t) * ∫ θ in (-L)..L, |θ| ^ 1 * Real.exp (-a * θ ^ 2)
          ≤ (40 * t) * (2 * t ^ 3) := mul_le_mul_of_nonneg_left h' (by positivity)
        _ = 80 * s ^ 32 := by unfold t; ring
        _ ≤ 80 * s ^ 28 := by linarith
    have hb2 : (3 / t ^ 4) * ∫ θ in (-L)..L, θ ^ 4 * Real.exp (-a * θ ^ 2) ≤ 18 * s ^ 28 := by
      have h' : (3 / (4 * a ^ 2)) * Real.sqrt (Real.pi / a) ≤ 6 * t ^ 6 * s ^ 12 := by
        have h1' : 3 / (4 * a ^ 2) ≤ 3 * t ^ 6 := by
          have : 3 / (4 * a ^ 2) = (3 / 4) * (1 / a ^ 2) := by field_simp
          linarith
        calc (3 / (4 * a ^ 2)) * Real.sqrt (Real.pi / a)
            ≤ (3 * t ^ 6) * (2 * s ^ 12) := mul_le_mul h1' hsqa_le2 (Real.sqrt_nonneg _) (by positivity)
          _ = 6 * t ^ 6 * s ^ 12 := by ring
      calc (3 / t ^ 4) * ∫ θ in (-L)..L, θ ^ 4 * Real.exp (-a * θ ^ 2)
          ≤ (3 / t ^ 4) * (6 * t ^ 6 * s ^ 12) := mul_le_mul_of_nonneg_left (hg4.trans h') (by positivity)
        _ = 18 * s ^ 28 := by unfold t; field_simp <;> ring
    have hb3 : (24 * t ^ 2) * ∫ θ in (-L)..L, Real.exp (-a * θ ^ 2) ≤ 48 * s ^ 28 := by
      calc (24 * t ^ 2) * ∫ θ in (-L)..L, Real.exp (-a * θ ^ 2)
          ≤ (24 * t ^ 2) * (2 * s ^ 12) := mul_le_mul_of_nonneg_left (hg0.trans hsqa_le2) (by positivity)
        _ = 48 * s ^ 28 := by unfold t; ring
    have hdiv_sqrt2 : Real.exp (2 * A0 / t) / Real.sqrt 2 ≤ Real.exp (2 * A0 / t) :=
      div_le_self (le_of_lt (Real.exp_pos _)) (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
    calc ‖∫ θ in (-L)..L, (K_d θ * fP θ - M_d θ)‖
        ≤ ∫ θ in (-L)..L, ‖K_d θ * fP θ - M_d θ‖ := h1
      _ ≤ (Real.exp (2 * A0 / t) / Real.sqrt 2) * (500 * s ^ 28) :=
          hmono.trans (mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ s ^ 28 by positivity]) (by positivity))
      _ ≤ Real.exp (2 * A0 / t) * (500 * s ^ 28) := mul_le_mul_of_nonneg_right hdiv_sqrt2 (by positivity)
      _ = 500 * s ^ 28 * Real.exp (2 * A0 / t) := by ring
  -- Outer arcs: ‖K_d θ‖ ≤ 3
  have hKd_outer : ∀ θ : ℝ, ‖K_d θ‖ ≤ 3 := by
    intro θ; unfold K_d
    have hq_le : ‖Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp]; simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
      exact Real.exp_le_one_iff.mpr (by linarith)
    have s1 := norm_sub_le (1 - Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) (t : ℂ)
    have s2 := norm_sub_le (1 : ℂ) (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)))
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0)] at s1
    rw [norm_one] at s2
    linarith
  have hD_T2 : ‖∫ θ in (-Real.pi)..(-L), K_d θ * fP θ‖ ≤ 24 * s ^ 28 * Real.exp (2 * A0 / t) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := 6 * Real.exp (2 * A0 / t) * s ^ 40)
      (a := -Real.pi) (b := -L) (f := fun θ => K_d θ * fP θ) fun θ hθ => by
        rw [Set.uIoc_of_le (by linarith)] at hθ
        rw [norm_mul]
        have hP := outer_arc_P_norm_le (θ := θ) hs0 hs
          (by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.2])
          (by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.1]) hn
        calc ‖K_d θ‖ * ‖fP θ‖ ≤ 3 * (2 * Real.exp (2 * A0 / t) * s ^ 40) :=
              mul_le_mul (hKd_outer θ) hP (norm_nonneg _) (by norm_num)
          _ = 6 * Real.exp (2 * A0 / t) * s ^ 40 := by ring
    have hlen : |-L - -Real.pi| ≤ 4 := by rw [abs_of_nonneg (by linarith)]; linarith [Real.pi_lt_four]
    have hs40 : s ^ 40 ≤ s ^ 28 := by
      calc s ^ 40 = s ^ 28 * s ^ 12 := by ring
        _ ≤ s ^ 28 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hs0) (by linarith)) (by positivity)
        _ = s ^ 28 := mul_one _
    calc ‖∫ θ in (-Real.pi)..(-L), K_d θ * fP θ‖
        ≤ (6 * Real.exp (2 * A0 / t) * s ^ 40) * |-L - -Real.pi| := hb
      _ ≤ (6 * Real.exp (2 * A0 / t) * s ^ 28) * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs40 (by positivity)) hlen (abs_nonneg _) (by positivity)
      _ = 24 * s ^ 28 * Real.exp (2 * A0 / t) := by ring
  have hD_T3 : ‖∫ θ in L..Real.pi, K_d θ * fP θ‖ ≤ 24 * s ^ 28 * Real.exp (2 * A0 / t) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := 6 * Real.exp (2 * A0 / t) * s ^ 40)
      (a := L) (b := Real.pi) (f := fun θ => K_d θ * fP θ) fun θ hθ => by
        rw [Set.uIoc_of_le hLpi] at hθ
        rw [norm_mul]
        have hP := outer_arc_P_norm_le (θ := θ) hs0 hs
          (by rw [abs_of_pos (lt_trans hL0 hθ.1)]; exact le_of_lt hθ.1)
          (by rw [abs_of_pos (lt_trans hL0 hθ.1)]; exact hθ.2) hn
        calc ‖K_d θ‖ * ‖fP θ‖ ≤ 3 * (2 * Real.exp (2 * A0 / t) * s ^ 40) :=
              mul_le_mul (hKd_outer θ) hP (norm_nonneg _) (by norm_num)
          _ = 6 * Real.exp (2 * A0 / t) * s ^ 40 := by ring
    have hlen : |Real.pi - L| ≤ 4 := by rw [abs_of_nonneg (by linarith)]; linarith [Real.pi_lt_four]
    have hs40 : s ^ 40 ≤ s ^ 28 := by
      calc s ^ 40 = s ^ 28 * s ^ 12 := by ring
        _ ≤ s ^ 28 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hs0) (by linarith)) (by positivity)
        _ = s ^ 28 := mul_one _
    calc ‖∫ θ in L..Real.pi, K_d θ * fP θ‖
        ≤ (6 * Real.exp (2 * A0 / t) * s ^ 40) * |Real.pi - L| := hb
      _ ≤ (6 * Real.exp (2 * A0 / t) * s ^ 28) * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs40 (by positivity)) hlen (abs_nonneg _) (by positivity)
      _ = 24 * s ^ 28 * Real.exp (2 * A0 / t) := by ring
  -- Combine inner + outer arcs
  have habs_norm : |((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ)) - t * (Spec.qodd n : ℝ)| =
      ‖((Spec.qodd n : ℂ) - (Spec.qodd (n - 1) : ℂ)) - (t : ℂ) * (Spec.qodd n : ℂ)‖ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [habs_norm, hsub_int,
    integral_split_symm (f := fun θ => K_d θ * fP θ) (le_of_lt hL0) hLpi (hKd_cont.mul hP_cont),
    norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
  have hinner_eq : ∫ θ in (-L)..L, K_d θ * fP θ = ∫ θ in (-L)..L, (K_d θ * fP θ - M_d θ) := by
    rw [intervalIntegral.integral_sub (f := fun θ => K_d θ * fP θ)
      ((hKd_cont.mul hP_cont).intervalIntegrable (μ := volume) (-L) L)
      (hMd_cont.intervalIntegrable (μ := volume) (-L) L), hMd_zero, sub_zero]
  rw [hinner_eq]
  have hsum : ‖(∫ θ in (-L)..L, (K_d θ * fP θ - M_d θ)) +
      (∫ θ in (-Real.pi)..(-L), K_d θ * fP θ) + (∫ θ in L..Real.pi, K_d θ * fP θ)‖ ≤
      600 * s ^ 28 * Real.exp (2 * A0 / t) := by
    have s1 := norm_add_le
      ((∫ θ in (-L)..L, (K_d θ * fP θ - M_d θ)) + (∫ θ in (-Real.pi)..(-L), K_d θ * fP θ))
      (∫ θ in L..Real.pi, K_d θ * fP θ)
    have s2 := norm_add_le (∫ θ in (-L)..L, (K_d θ * fP θ - M_d θ)) (∫ θ in (-Real.pi)..(-L), K_d θ * fP θ)
    linarith only [s1, s2, hD_T1, hD_T2, hD_T3, show 0 ≤ s ^ 28 * Real.exp (2 * A0 / t) by positivity,
      show 500 * s ^ 28 * Real.exp (2 * A0 / t) = 500 * (s ^ 28 * Real.exp (2 * A0 / t)) by ring,
      show 24 * s ^ 28 * Real.exp (2 * A0 / t) = 24 * (s ^ 28 * Real.exp (2 * A0 / t)) by ring,
      show 600 * s ^ 28 * Real.exp (2 * A0 / t) = 600 * (s ^ 28 * Real.exp (2 * A0 / t)) by ring]
  have h2pi : (2 * Real.pi)⁻¹ ≤ 1 / 6 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  calc (2 * Real.pi)⁻¹ * _ ≤ (1 / 6) * (600 * s ^ 28 * Real.exp (2 * A0 / t)) :=
        mul_le_mul h2pi hsum (norm_nonneg _) (by norm_num)
    _ ≤ 30000 * s ^ 28 * Real.exp (2 * A0 / t) := by
        linarith [show 0 ≤ s ^ 28 * Real.exp (2 * A0 / t) by positivity,
          show (1 / 6) * (600 * s ^ 28 * Real.exp (2 * A0 / t)) = 100 * (s ^ 28 * Real.exp (2 * A0 / t)) by ring,
          show 30000 * s ^ 28 * Real.exp (2 * A0 / t) = 30000 * (s ^ 28 * Real.exp (2 * A0 / t)) by ring]

/-! ## Section 5: Uniform Laurent remainder bound `‖Err_k(n)‖ / q(n) ≤ 10^22 / k^3` -/

set_option maxHeartbeats 800000 in
/-- **Uniform Laurent remainder bound**, given the marked-row convolution identities for `b(k, n)`
and `b(k + 1, n)`: for every odd `k ≥ 10^30` and every `n` with positive saddle
parameter `t = s^8 = √(A_0 / n) ≤ 2 / k^2` (implied by `crossingY k n ≥ 1/2`, which is equivalent
to `t ≤ 2 / (k * (k + 1))`), `‖Err_k(n)‖ / (Spec.qodd n : ℝ) ≤ 10^22 / k^3`. -/
theorem errK_div_qodd_bound {k n : Nat} (hodd : k % 2 = 1) (hk : 10 ^ 30 ≤ k)
    {s : ℝ} (hs0 : 0 < s) (hn : (n : ℝ) = A0 / (s ^ 8) ^ 2)
    (ht_le : s ^ 8 ≤ 2 / (k : ℝ) ^ 2)
    (hbk : (Spec.b k n : Int) = Spec.conv (fun m => (Spec.qodd m : Int)) (Spec.ratio k) n)
    (hbk1 : (Spec.b (k + 1) n : Int) = Spec.conv (fun m => (Spec.qodd m : Int)) (Spec.ratio (k + 1)) n) :
    ‖(((Spec.b k n : ℂ) - (Spec.b (k + 1) n : ℂ)) -
      (DaC k * (Spec.Qsum n : ℂ) + DeC k * (Spec.qodd n : ℂ) +
        DfC k * ((Spec.qodd n : ℂ) - (Spec.qodd (n - 1) : ℂ))))‖ / (Spec.qodd n : ℝ) ≤
      (10 : ℝ) ^ 22 / (k : ℝ) ^ 3 := by
  set t := s ^ 8
  have ht0 : 0 < t := pow_pos hs0 8
  have hkR : (10 : ℝ) ^ 30 ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_big : (1000000 : ℝ) ≤ (k : ℝ) := le_trans (by norm_num) hkR
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1 : 1 ≤ k := by omega
  have hk6 : 6 ≤ k := by omega
  -- Deduce s ≤ 10^{-7} from t = s^8 ≤ 2 / k^2 ≤ 2 / 10^60 < 10^{-56}
  have hs : s ≤ 1 / 10000000 := by
    by_contra hlt
    push Not at hlt
    have h1 : (1 / 10000000 : ℝ) ^ 8 < s ^ 8 := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    have hk2 : ((10 : ℝ) ^ 30) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hkR 2
    have h2 : 2 / (k : ℝ) ^ 2 ≤ 2 / ((10 : ℝ) ^ 30) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hk2
    have h3 : 2 / ((10 : ℝ) ^ 30) ^ 2 < (1 / 10000000 : ℝ) ^ 8 := by norm_num
    linarith
  have ht1 : t ≤ 1 / 10 := by
    calc t = s ^ 8 := rfl
      _ ≤ (1 / 10000000 : ℝ) ^ 8 := pow_le_pow_left₀ (le_of_lt hs0) hs 8
      _ ≤ 1 / 10 := by norm_num
  have hn1 : 1 ≤ n := by
    have hgt : (1 : ℝ) ≤ (n : ℝ) := by
      rw [hn, one_le_div (by positivity)]
      have h1 : t ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt ht0) ht1 2
      have h2 : (1 / 10 : ℝ) ^ 2 ≤ 1 / 2 := by norm_num
      linarith [A0_gt]
    exact_mod_cast hgt
  have hq_lo := qodd_lower hs0 hs hn
  -- Rewrite Err_k via errK_eq_integral and split at the two-scale cutoff θ0 = max (300 √k s^12) (s^10)
  rw [errK_eq_integral k n hk1 hn1 ht0 hbk hbk1]
  set θ0 : ℝ := max (300 * Real.sqrt (k : ℝ) * s ^ 12) (s ^ 10)
  have hθ0_pos : 0 < θ0 := lt_of_lt_of_le (pow_pos hs0 10) (le_max_right _ _)
  have hθ0_le_t : θ0 ≤ t := by
    apply max_le
    · -- 300 * √k * s^12 = t * (300 * √k * s^4), and (300 * √k * s^4)^2 = 90000 * k * t ≤ 180000 / k ≤ 1
      have hsq : (300 * Real.sqrt (k : ℝ) * s ^ 4) ^ 2 ≤ 1 := by
        have h1 : (300 * Real.sqrt (k : ℝ) * s ^ 4) ^ 2 = 90000 * (k : ℝ) * t := by
          unfold t; rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hkpos)]; ring
        rw [h1]
        have h2 : 90000 * (k : ℝ) * t ≤ 90000 * (k : ℝ) * (2 / (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left ht_le (by positivity)
        have h3 : 90000 * (k : ℝ) * (2 / (k : ℝ) ^ 2) = 180000 / (k : ℝ) := by field_simp <;> ring
        have h4 : 180000 / (k : ℝ) ≤ 1 := by rw [div_le_one hkpos]; linarith
        linarith
      have hfac : 300 * Real.sqrt (k : ℝ) * s ^ 4 ≤ 1 := by nlinarith [show 0 ≤ 300 * Real.sqrt (k : ℝ) * s ^ 4 by positivity]
      calc 300 * Real.sqrt (k : ℝ) * s ^ 12 = t * (300 * Real.sqrt (k : ℝ) * s ^ 4) := by unfold t; ring
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left hfac (le_of_lt ht0)
        _ = t := mul_one _
    · calc s ^ 10 = t * s ^ 2 := by unfold t; ring
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hs0) (by linarith)) (le_of_lt ht0)
        _ = t := mul_one _
  have hθ0_le_pi : θ0 ≤ Real.pi := by linarith [Real.pi_gt_three]
  set g : ℝ → ℂ := fun θ =>
    (P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
      deltaK k (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)))) *
      Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ)))
  have hg_cont : Continuous g :=
    ((continuous_P_cplx_circle ht0).mul (continuous_deltaK_circle k ht0)).mul (by fun_prop)
  -- Shared bound on ‖P_cplx(exp(-t+Iθ)) * exp(n*(t-Iθ))‖ via norm_P_cplx_minor
  have hP_minor_all : ∀ θ : ℝ, |θ| ≤ Real.pi →
      ‖P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
        Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ)))‖ ≤
        2 * Real.exp (2 * A0 / t) * Real.exp (-min (θ ^ 2 / t ^ 3) (1 / t) / 20000) := by
    intro θ hθpi
    rw [norm_mul, Complex.norm_exp]
    have hre_n : ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ))).re = A0 / t := by
      rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero]
      rw [hn]; unfold t; field_simp <;> ring
    rw [hre_n]
    have hmin := norm_P_cplx_minor ht0 ht1 hθpi
    have hPre := P_cplx_real_le_exp ht0
    have hPre_le : (P_cplx (Complex.exp (-(t : ℂ)))).re ≤ 2 * Real.exp (A0 / t) := by
      have h1 : Real.pi ^ 2 / (12 * t) - Real.log 2 / 2 + t ≤ A0 / t + t := by
        unfold A0
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        linarith [show Real.pi ^ 2 / (12 * t) = Real.pi ^ 2 / 12 / t by field_simp]
      have h2 : Real.exp t ≤ 2 := by
        have h1t : 1 / 2 ≤ 1 - t := by linarith
        have hge : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
        have hinv := inv_anti₀ (by linarith : (0 : ℝ) < 1 / 2) (le_trans h1t hge)
        rw [Real.exp_neg, one_div, inv_inv, inv_inv] at hinv; exact hinv
      calc (P_cplx (Complex.exp (-(t : ℂ)))).re
          ≤ Real.exp (Real.pi ^ 2 / (12 * t) - Real.log 2 / 2 + t) := hPre
        _ ≤ Real.exp (A0 / t + t) := Real.exp_le_exp.mpr h1
        _ = Real.exp (A0 / t) * Real.exp t := Real.exp_add _ _
        _ ≤ Real.exp (A0 / t) * 2 := mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos _))
        _ = 2 * Real.exp (A0 / t) := mul_comm _ _
    have h1 := le_trans hmin (mul_le_mul_of_nonneg_right hPre_le (le_of_lt (Real.exp_pos _)))
    calc ‖P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)))‖ * Real.exp (A0 / t)
        ≤ (2 * Real.exp (A0 / t) * Real.exp (-min (θ ^ 2 / t ^ 3) (1 / t) / 20000)) * Real.exp (A0 / t) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
      _ = 2 * (Real.exp (A0 / t) * Real.exp (A0 / t)) * Real.exp (-min (θ ^ 2 / t ^ 3) (1 / t) / 20000) := by ring
      _ = 2 * Real.exp (2 * A0 / t) * Real.exp (-min (θ ^ 2 / t ^ 3) (1 / t) / 20000) := by
          rw [← Real.exp_add, show A0 / t + A0 / t = 2 * A0 / t by ring]
  -- Part 1: Major arc [-θ0, θ0]
  have hMaj : ‖∫ θ in (-θ0)..θ0, g θ‖ ≤
      (10 : ℝ) ^ 20 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t) := by
    set a' : ℝ := 1 / (20000 * t ^ 3)
    have ha'0 : 0 < a' := by unfold a'; positivity
    have h1 := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := g) (by linarith : -θ0 ≤ θ0)
    have hpt : ∀ θ ∈ Set.Icc (-θ0) θ0, ‖g θ‖ ≤
        (40000000000 * Real.exp (2 * A0 / t)) * (
          (2 * (k : ℝ) * t ^ 2) * Real.exp (-a' * θ ^ 2) +
          (2 * (k : ℝ)) * (θ ^ 2 * Real.exp (-a' * θ ^ 2)) +
          (4 * (k : ℝ) ^ 3 * t ^ 3) * Real.exp (-a' * θ ^ 2) +
          (4 * (k : ℝ) ^ 3) * (|θ| ^ 3 * Real.exp (-a' * θ ^ 2))) := by
      intro θ hθ
      have hθabs : |θ| ≤ θ0 := abs_le.mpr hθ
      have hθ_le_t : |θ| ≤ t := le_trans hθabs hθ0_le_t
      have hθpi : |θ| ≤ Real.pi := le_trans hθabs hθ0_le_pi
      set z : ℂ := (t : ℂ) - Complex.I * (θ : ℂ)
      have hzre : 0 < z.re := by unfold z; simp [ht0]
      have hnegz : -(t : ℂ) + Complex.I * (θ : ℂ) = -z := by unfold z; ring
      have hzn : ‖z‖ ≤ t + |θ| := by
        unfold z
        calc ‖(t : ℂ) - Complex.I * (θ : ℂ)‖ ≤ ‖(t : ℂ)‖ + ‖Complex.I * (θ : ℂ)‖ := norm_sub_le _ _
          _ = t + |θ| := by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0), norm_mul,
              Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hzn_maj : ‖z‖ ≤ 1 / (1000 * ((k : ℝ) + 1)) := by
        have h2t : ‖z‖ ≤ 2 * t := by linarith
        have h4k2 : 2 * t ≤ 4 / (k : ℝ) ^ 2 := by
          linarith [show 4 / (k : ℝ) ^ 2 = 2 * (2 / (k : ℝ) ^ 2) by ring]
        have hcmp : 4 / (k : ℝ) ^ 2 ≤ 1 / (1000 * ((k : ℝ) + 1)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hk_big]
        linarith
      have hdK := norm_deltaK_major k hodd hk6 hzre hzn_maj
      have hzn2 : ‖z‖ ^ 2 ≤ 2 * (t ^ 2 + θ ^ 2) := by
        have h := pow_le_pow_left₀ (norm_nonneg z) hzn 2
        have hsq : |θ| ^ 2 = θ ^ 2 := sq_abs θ
        nlinarith only [h, hsq, sq_nonneg (t - |θ|)]
      have hzn3 : ‖z‖ ^ 3 ≤ 4 * (t ^ 3 + |θ| ^ 3) := by
        have h := pow_le_pow_left₀ (norm_nonneg z) hzn 3
        have hdiff : 4 * (t ^ 3 + |θ| ^ 3) - (t + |θ|) ^ 3 = 3 * (t + |θ|) * (t - |θ|) ^ 2 := by ring
        have hnn : 0 ≤ 3 * (t + |θ|) * (t - |θ|) ^ 2 := by positivity
        linarith
      have hmin_eq : min (θ ^ 2 / t ^ 3) (1 / t) = θ ^ 2 / t ^ 3 := by
        apply min_eq_left
        have hθ2 : θ ^ 2 ≤ t ^ 2 := by rw [← sq_abs θ]; exact pow_le_pow_left₀ (abs_nonneg θ) hθ_le_t 2
        calc θ ^ 2 / t ^ 3 ≤ t ^ 2 / t ^ 3 := div_le_div_of_nonneg_right hθ2 (by positivity)
          _ = 1 / t := by field_simp
      have hP_b := hP_minor_all θ hθpi
      rw [hmin_eq, show -(θ ^ 2 / t ^ 3) / 20000 = -a' * θ ^ 2 by unfold a'; ring] at hP_b
      have hg_rew : g θ = (P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
          Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ)))) *
          deltaK k (Complex.exp (-z)) := by
        unfold g; rw [hnegz]; ring
      rw [hg_rew, norm_mul]
      have hcomb := mul_le_mul hP_b hdK (norm_nonneg _) (by positivity)
      have hinner : (k : ℝ) * ‖z‖ ^ 2 + (k : ℝ) ^ 3 * ‖z‖ ^ 3 ≤
          2 * (k : ℝ) * t ^ 2 + 2 * (k : ℝ) * θ ^ 2 + 4 * (k : ℝ) ^ 3 * t ^ 3 + 4 * (k : ℝ) ^ 3 * |θ| ^ 3 := by
        have h1' := mul_le_mul_of_nonneg_left hzn2 (le_of_lt hkpos)
        have h2' := mul_le_mul_of_nonneg_left hzn3 (le_of_lt (pow_pos hkpos 3))
        linarith [show (k : ℝ) * (2 * (t ^ 2 + θ ^ 2)) = 2 * (k : ℝ) * t ^ 2 + 2 * (k : ℝ) * θ ^ 2 by ring,
          show (k : ℝ) ^ 3 * (4 * (t ^ 3 + |θ| ^ 3)) = 4 * (k : ℝ) ^ 3 * t ^ 3 + 4 * (k : ℝ) ^ 3 * |θ| ^ 3 by ring]
      calc _ ≤ (2 * Real.exp (2 * A0 / t) * Real.exp (-a' * θ ^ 2)) *
            (20000000000 * (2 * (k : ℝ) * t ^ 2 + 2 * (k : ℝ) * θ ^ 2 +
              4 * (k : ℝ) ^ 3 * t ^ 3 + 4 * (k : ℝ) ^ 3 * |θ| ^ 3)) :=
            hcomb.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        _ = (40000000000 * Real.exp (2 * A0 / t)) * (
              (2 * (k : ℝ) * t ^ 2) * Real.exp (-a' * θ ^ 2) +
              (2 * (k : ℝ)) * (θ ^ 2 * Real.exp (-a' * θ ^ 2)) +
              (4 * (k : ℝ) ^ 3 * t ^ 3) * Real.exp (-a' * θ ^ 2) +
              (4 * (k : ℝ) ^ 3) * (|θ| ^ 3 * Real.exp (-a' * θ ^ 2))) := by ring
    have hi1 : IntervalIntegrable (fun θ : ℝ => (2 * (k : ℝ) * t ^ 2) * Real.exp (-a' * θ ^ 2)) volume (-θ0) θ0 :=
      (by fun_prop : Continuous _).intervalIntegrable (-θ0) θ0
    have hi2 : IntervalIntegrable (fun θ : ℝ => (2 * (k : ℝ)) * (θ ^ 2 * Real.exp (-a' * θ ^ 2))) volume (-θ0) θ0 :=
      (by fun_prop : Continuous _).intervalIntegrable (-θ0) θ0
    have hi3 : IntervalIntegrable (fun θ : ℝ => (4 * (k : ℝ) ^ 3 * t ^ 3) * Real.exp (-a' * θ ^ 2)) volume (-θ0) θ0 :=
      (by fun_prop : Continuous _).intervalIntegrable (-θ0) θ0
    have hi4 : IntervalIntegrable (fun θ : ℝ => (4 * (k : ℝ) ^ 3) * (|θ| ^ 3 * Real.exp (-a' * θ ^ 2))) volume (-θ0) θ0 :=
      (by fun_prop : Continuous _).intervalIntegrable (-θ0) θ0
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      (hg_cont.norm.intervalIntegrable (-θ0) θ0)
      ((((hi1.add hi2).add hi3).add hi4).const_mul _) hpt
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
      intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hsqa' : Real.sqrt (Real.pi / a') ≤ 300 * s ^ 12 := by
      have h1 : Real.pi / a' = (20000 * Real.pi) * (s ^ 12) ^ 2 := by unfold a' t; field_simp <;> ring
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      have h300 : Real.sqrt (20000 * Real.pi) ≤ 300 := by
        rw [show (300 : ℝ) = Real.sqrt 90000 by rw [show (90000 : ℝ) = 300 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
      exact mul_le_mul_of_nonneg_right h300 (pow_nonneg (le_of_lt hs0) 12)
    have hg0 := (integral_gaussian_symm_le ha'0 (le_of_lt hθ0_pos)).trans hsqa'
    have hg2 := integral_gaussian_sq_le ha'0 (le_of_lt hθ0_pos)
    have hm1 : ∫ θ in (-θ0)..θ0, |θ| ^ 3 * Real.exp (-a' * θ ^ 2) ≤ 1 / a' ^ 2 := by
      have h := integral_gaussian_abs_odd_le 1 ha'0 (le_of_lt hθ0_pos)
      rw [show 2 * 1 + 1 = 3 by rfl, show (1 : Nat).factorial = 1 by rfl, Nat.cast_one,
        show (1 : Nat) + 1 = 2 by rfl] at h
      exact h
    have ht2_k : t ^ 2 ≤ 4 / (k : ℝ) ^ 4 := by
      have h := pow_le_pow_left₀ (le_of_lt ht0) ht_le 2
      calc t ^ 2 ≤ (2 / (k : ℝ) ^ 2) ^ 2 := h
        _ = 4 / (k : ℝ) ^ 4 := by field_simp <;> ring
    have ht3_k : t ^ 3 ≤ 8 / (k : ℝ) ^ 6 := by
      have h := pow_le_pow_left₀ (le_of_lt ht0) ht_le 3
      calc t ^ 3 ≤ (2 / (k : ℝ) ^ 2) ^ 3 := h
        _ = 8 / (k : ℝ) ^ 6 := by field_simp <;> ring
    have hbA : (2 * (k : ℝ) * t ^ 2) * ∫ θ in (-θ0)..θ0, Real.exp (-a' * θ ^ 2) ≤
        2400 / (k : ℝ) ^ 3 * s ^ 12 := by
      have hk_t2 : (k : ℝ) * t ^ 2 ≤ 4 / (k : ℝ) ^ 3 := by
        calc (k : ℝ) * t ^ 2 ≤ (k : ℝ) * (4 / (k : ℝ) ^ 4) := mul_le_mul_of_nonneg_left ht2_k (le_of_lt hkpos)
          _ = 4 / (k : ℝ) ^ 3 := by field_simp <;> ring
      calc (2 * (k : ℝ) * t ^ 2) * ∫ θ in (-θ0)..θ0, Real.exp (-a' * θ ^ 2)
          ≤ (2 * (4 / (k : ℝ) ^ 3)) * (300 * s ^ 12) :=
            mul_le_mul (by linarith [show 2 * (k : ℝ) * t ^ 2 = 2 * ((k : ℝ) * t ^ 2) by ring])
              hg0 (intervalIntegral.integral_nonneg (by linarith) fun _ _ => le_of_lt (Real.exp_pos _)) (by positivity)
        _ = 2400 / (k : ℝ) ^ 3 * s ^ 12 := by ring
    have hbB : (2 * (k : ℝ)) * ∫ θ in (-θ0)..θ0, θ ^ 2 * Real.exp (-a' * θ ^ 2) ≤
        48000000 / (k : ℝ) ^ 3 * s ^ 12 := by
      have h2a : 1 / (2 * a') = 10000 * t ^ 3 := by unfold a'; field_simp <;> ring
      have hg2' : ∫ θ in (-θ0)..θ0, θ ^ 2 * Real.exp (-a' * θ ^ 2) ≤ 3000000 * t ^ 3 * s ^ 12 := by
        calc _ ≤ (1 / (2 * a')) * Real.sqrt (Real.pi / a') := hg2
          _ = (10000 * t ^ 3) * Real.sqrt (Real.pi / a') := by rw [h2a]
          _ ≤ (10000 * t ^ 3) * (300 * s ^ 12) := mul_le_mul_of_nonneg_left hsqa' (by positivity)
          _ = 3000000 * t ^ 3 * s ^ 12 := by ring
      have hkt3 : (k : ℝ) * t ^ 3 ≤ 8 / (k : ℝ) ^ 3 := by
        have hk2_1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk_big]
        calc (k : ℝ) * t ^ 3 ≤ (k : ℝ) * (8 / (k : ℝ) ^ 6) := mul_le_mul_of_nonneg_left ht3_k (le_of_lt hkpos)
          _ = (8 / (k : ℝ) ^ 3) / (k : ℝ) ^ 2 := by field_simp <;> ring
          _ ≤ 8 / (k : ℝ) ^ 3 := div_le_self (by positivity) hk2_1
      calc (2 * (k : ℝ)) * ∫ θ in (-θ0)..θ0, θ ^ 2 * Real.exp (-a' * θ ^ 2)
          ≤ (2 * (k : ℝ)) * (3000000 * t ^ 3 * s ^ 12) := mul_le_mul_of_nonneg_left hg2' (by positivity)
        _ = 6000000 * ((k : ℝ) * t ^ 3) * s ^ 12 := by ring
        _ ≤ 6000000 * (8 / (k : ℝ) ^ 3) * s ^ 12 :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (le_of_lt hs0) 12)
        _ = 48000000 / (k : ℝ) ^ 3 * s ^ 12 := by ring
    have hbC : (4 * (k : ℝ) ^ 3 * t ^ 3) * ∫ θ in (-θ0)..θ0, Real.exp (-a' * θ ^ 2) ≤
        9600 / (k : ℝ) ^ 3 * s ^ 12 := by
      have hk3t3 : (k : ℝ) ^ 3 * t ^ 3 ≤ 8 / (k : ℝ) ^ 3 := by
        calc (k : ℝ) ^ 3 * t ^ 3 ≤ (k : ℝ) ^ 3 * (8 / (k : ℝ) ^ 6) :=
              mul_le_mul_of_nonneg_left ht3_k (by positivity)
          _ = 8 / (k : ℝ) ^ 3 := by field_simp <;> ring
      calc (4 * (k : ℝ) ^ 3 * t ^ 3) * ∫ θ in (-θ0)..θ0, Real.exp (-a' * θ ^ 2)
          ≤ (4 * (8 / (k : ℝ) ^ 3)) * (300 * s ^ 12) :=
            mul_le_mul (by linarith [show 4 * (k : ℝ) ^ 3 * t ^ 3 = 4 * ((k : ℝ) ^ 3 * t ^ 3) by ring])
              hg0 (intervalIntegral.integral_nonneg (by linarith) fun _ _ => le_of_lt (Real.exp_pos _)) (by positivity)
        _ = 9600 / (k : ℝ) ^ 3 * s ^ 12 := by ring
    have hbD : (4 * (k : ℝ) ^ 3) * ∫ θ in (-θ0)..θ0, |θ| ^ 3 * Real.exp (-a' * θ ^ 2) ≤
        1600000000 / (k : ℝ) ^ 3 * s ^ 12 := by
      have ha'2 : 1 / a' ^ 2 = 400000000 * t ^ 6 := by unfold a'; field_simp <;> ring
      have ht6_le : (k : ℝ) ^ 3 * t ^ 6 ≤ 1 / (k : ℝ) ^ 3 * s ^ 12 := by
        have ht4 : t ^ 4 ≤ 16 / (k : ℝ) ^ 8 := by
          have h := pow_le_pow_left₀ (le_of_lt ht0) ht_le 4
          calc t ^ 4 ≤ (2 / (k : ℝ) ^ 2) ^ 4 := h
            _ = 16 / (k : ℝ) ^ 8 := by field_simp <;> ring
        have h16k2 : 16 / (k : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hk_big]
        have hs4 : s ^ 4 ≤ 1 := pow_le_one₀ (le_of_lt hs0) (by linarith)
        calc (k : ℝ) ^ 3 * t ^ 6 = ((k : ℝ) ^ 3 * t ^ 4) * s ^ 4 * s ^ 12 := by unfold t; ring
          _ ≤ ((k : ℝ) ^ 3 * (16 / (k : ℝ) ^ 8)) * 1 * s ^ 12 := by
              have h1' : (k : ℝ) ^ 3 * t ^ 4 ≤ (k : ℝ) ^ 3 * (16 / (k : ℝ) ^ 8) :=
                mul_le_mul_of_nonneg_left ht4 (by positivity)
              have h2' := mul_le_mul h1' hs4 (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right h2' (by positivity)
          _ = (16 / (k : ℝ) ^ 2) * (1 / (k : ℝ) ^ 3 * s ^ 12) := by field_simp <;> ring
          _ ≤ 1 * (1 / (k : ℝ) ^ 3 * s ^ 12) := mul_le_mul_of_nonneg_right h16k2 (by positivity)
          _ = 1 / (k : ℝ) ^ 3 * s ^ 12 := one_mul _
      calc (4 * (k : ℝ) ^ 3) * ∫ θ in (-θ0)..θ0, |θ| ^ 3 * Real.exp (-a' * θ ^ 2)
          ≤ (4 * (k : ℝ) ^ 3) * (400000000 * t ^ 6) :=
            mul_le_mul_of_nonneg_left (by rwa [ha'2] at hm1) (by positivity)
        _ = 1600000000 * ((k : ℝ) ^ 3 * t ^ 6) := by ring
        _ ≤ 1600000000 * (1 / (k : ℝ) ^ 3 * s ^ 12) := mul_le_mul_of_nonneg_left ht6_le (by norm_num)
        _ = 1600000000 / (k : ℝ) ^ 3 * s ^ 12 := by ring
    have hsum_m :
        (2 * (k : ℝ) * t ^ 2) * (∫ θ in (-θ0)..θ0, Real.exp (-a' * θ ^ 2)) +
        (2 * (k : ℝ)) * (∫ θ in (-θ0)..θ0, θ ^ 2 * Real.exp (-a' * θ ^ 2)) +
        (4 * (k : ℝ) ^ 3 * t ^ 3) * (∫ θ in (-θ0)..θ0, Real.exp (-a' * θ ^ 2)) +
        (4 * (k : ℝ) ^ 3) * (∫ θ in (-θ0)..θ0, |θ| ^ 3 * Real.exp (-a' * θ ^ 2)) ≤
        2000000000 / (k : ℝ) ^ 3 * s ^ 12 := by
      have hnn : 0 ≤ 1 / (k : ℝ) ^ 3 * s ^ 12 := by positivity
      linarith only [hbA, hbB, hbC, hbD, hnn,
        show 2400 / (k : ℝ) ^ 3 * s ^ 12 = 2400 * (1 / (k : ℝ) ^ 3 * s ^ 12) by ring,
        show 48000000 / (k : ℝ) ^ 3 * s ^ 12 = 48000000 * (1 / (k : ℝ) ^ 3 * s ^ 12) by ring,
        show 9600 / (k : ℝ) ^ 3 * s ^ 12 = 9600 * (1 / (k : ℝ) ^ 3 * s ^ 12) by ring,
        show 1600000000 / (k : ℝ) ^ 3 * s ^ 12 = 1600000000 * (1 / (k : ℝ) ^ 3 * s ^ 12) by ring,
        show 2000000000 / (k : ℝ) ^ 3 * s ^ 12 = 2000000000 * (1 / (k : ℝ) ^ 3 * s ^ 12) by ring]
    calc ‖∫ θ in (-θ0)..θ0, g θ‖
        ≤ ∫ θ in (-θ0)..θ0, ‖g θ‖ := h1
      _ ≤ (40000000000 * Real.exp (2 * A0 / t)) * (2000000000 / (k : ℝ) ^ 3 * s ^ 12) :=
          hmono.trans (mul_le_mul_of_nonneg_left hsum_m (by positivity))
      _ = 80000000000000000000 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t) := by ring
      _ ≤ (10 : ℝ) ^ 20 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t) := by
          have hnum : (80000000000000000000 : ℝ) ≤ (10 : ℝ) ^ 20 := by norm_num
          have hnn : 0 ≤ 1 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t) := by positivity
          calc 80000000000000000000 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t)
              = 80000000000000000000 * (1 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t)) := by ring
            _ ≤ (10 : ℝ) ^ 20 * (1 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t)) :=
                mul_le_mul_of_nonneg_right hnum hnn
            _ = (10 : ℝ) ^ 20 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t) := by ring
  -- Part 2: Minor arc θ0 ≤ |θ| ≤ π
  have hMin_pt : ∀ θ : ℝ, θ0 ≤ |θ| → |θ| ≤ Real.pi →
      ‖g θ‖ ≤ 12800 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t) := by
    intro θ hlo hhi
    have hg_rew : g θ = (P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
        Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ)))) *
        deltaK k (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) := by unfold g; ring
    rw [hg_rew, norm_mul]
    have hP_b := hP_minor_all θ hhi
    have hdK := norm_deltaK_minor k hk6 ht0 (by linarith) θ
    have hmin_ge : 45000 * (k : ℝ) + 1 / (2 * s ^ 4) ≤ min (θ ^ 2 / t ^ 3) (1 / t) := by
      apply le_min
      · have h1 : 90000 * (k : ℝ) ≤ θ ^ 2 / t ^ 3 := by
          have hlo1 : 300 * Real.sqrt (k : ℝ) * s ^ 12 ≤ |θ| := le_trans (le_max_left _ _) hlo
          have hsq := pow_le_pow_left₀ (by positivity) hlo1 2
          rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hkpos)] at hsq
          rw [le_div_iff₀ (by positivity)]
          calc 90000 * (k : ℝ) * t ^ 3 = 300 ^ 2 * (k : ℝ) * (s ^ 12) ^ 2 := by unfold t; ring
            _ ≤ θ ^ 2 := hsq
        have h2 : 1 / s ^ 4 ≤ θ ^ 2 / t ^ 3 := by
          have hlo2 : s ^ 10 ≤ |θ| := le_trans (le_max_right _ _) hlo
          have hsq := pow_le_pow_left₀ (by positivity) hlo2 2
          rw [sq_abs] at hsq
          calc 1 / s ^ 4 = (s ^ 10) ^ 2 / t ^ 3 := by unfold t; field_simp <;> ring
            _ ≤ θ ^ 2 / t ^ 3 := div_le_div_of_nonneg_right hsq (by positivity)
        linarith [show 1 / (2 * s ^ 4) = (1 / 2) * (1 / s ^ 4) by ring]
      · have h1 : 45000 * (k : ℝ) ≤ 1 / (2 * t) := by
          have ht_inv : (k : ℝ) ^ 2 / 2 ≤ 1 / t := by
            rw [div_le_div_iff₀ (by norm_num) ht0]
            have := mul_le_mul_of_nonneg_left ht_le (show 0 ≤ (k : ℝ) ^ 2 by positivity)
            have heq : (k : ℝ) ^ 2 * (2 / (k : ℝ) ^ 2) = 2 := by field_simp
            linarith
          have hk_cmp : 45000 * (k : ℝ) ≤ (k : ℝ) ^ 2 / 4 := by nlinarith
          linarith [show 1 / (2 * t) = (1 / t) / 2 by field_simp]
        have h2 : 1 / (2 * s ^ 4) ≤ 1 / (2 * t) := by
          apply one_div_le_one_div_of_le (by positivity)
          have hs4 : s ^ 4 ≤ 1 := pow_le_one₀ (le_of_lt hs0) (by linarith)
          calc 2 * t = 2 * s ^ 4 * s ^ 4 := by unfold t; ring
            _ ≤ 2 * s ^ 4 * 1 := mul_le_mul_of_nonneg_left hs4 (by positivity)
            _ = 2 * s ^ 4 := mul_one _
        linarith [show 1 / (2 * t) + 1 / (2 * t) = 1 / t by field_simp <;> ring]
    have hexp_split : Real.exp (-min (θ ^ 2 / t ^ 3) (1 / t) / 20000) ≤
        Real.exp (-(9 / 4) * (k : ℝ)) * s ^ 20 := by
      have h1 : -min (θ ^ 2 / t ^ 3) (1 / t) / 20000 ≤ -(9 / 4) * (k : ℝ) + (-1 / (40000 * s ^ 4)) := by
        linarith [show -(45000 * (k : ℝ) + 1 / (2 * s ^ 4)) / 20000 =
          -(9 / 4) * (k : ℝ) + (-1 / (40000 * s ^ 4)) by field_simp <;> ring]
      calc Real.exp (-min (θ ^ 2 / t ^ 3) (1 / t) / 20000)
          ≤ Real.exp (-(9 / 4) * (k : ℝ) + (-1 / (40000 * s ^ 4))) := Real.exp_le_exp.mpr h1
        _ = Real.exp (-(9 / 4) * (k : ℝ)) * Real.exp (-1 / (40000 * s ^ 4)) := Real.exp_add _ _
        _ ≤ Real.exp (-(9 / 4) * (k : ℝ)) * s ^ 20 :=
            mul_le_mul_of_nonneg_left (exp_minor_half_le_s20 hs0 hs) (le_of_lt (Real.exp_pos _))
    have h4k_kill : (4 : ℝ) ^ k * Real.exp (-(9 / 4) * (k : ℝ)) ≤ 64 / (k : ℝ) ^ 3 := by
      have h4le : (4 : ℝ) ≤ Real.exp (3 / 2) := by
        have h1 : (7 / 6 : ℝ) ≤ Real.exp (1 / 6) := by linarith [Real.add_one_le_exp (1 / 6 : ℝ)]
        have h9 : (7 / 6 : ℝ) ^ 9 ≤ Real.exp (1 / 6) ^ 9 := pow_le_pow_left₀ (by norm_num) h1 9
        rw [← Real.exp_nat_mul] at h9
        have heq : (9 : Nat) * (1 / 6 : ℝ) = 3 / 2 := by norm_num
        rw [heq] at h9
        have h4 : (4 : ℝ) ≤ (7 / 6 : ℝ) ^ 9 := by norm_num
        linarith
      have h4k : (4 : ℝ) ^ k ≤ Real.exp ((3 / 2) * (k : ℝ)) := by
        calc (4 : ℝ) ^ k ≤ Real.exp (3 / 2) ^ k := pow_le_pow_left₀ (by norm_num) h4le k
          _ = Real.exp ((k : ℝ) * (3 / 2)) := (Real.exp_nat_mul (3 / 2) k).symm
          _ = Real.exp ((3 / 2) * (k : ℝ)) := by congr 1; ring
      have hexp_k : Real.exp (-(3 / 4) * (k : ℝ)) ≤ 64 / (k : ℝ) ^ 3 := by
        have h1 : (k : ℝ) / 4 ≤ Real.exp ((k : ℝ) / 4) := by linarith [Real.add_one_le_exp ((k : ℝ) / 4)]
        have h3 : ((k : ℝ) / 4) ^ 3 ≤ Real.exp ((k : ℝ) / 4) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
        rw [← Real.exp_nat_mul] at h3
        have heq : ((3 : Nat) : ℝ) * ((k : ℝ) / 4) = (3 / 4) * (k : ℝ) := by push_cast; ring
        rw [heq] at h3
        have hinv := inv_anti₀ (by positivity : (0 : ℝ) < ((k : ℝ) / 4) ^ 3) h3
        rw [← Real.exp_neg] at hinv
        calc Real.exp (-(3 / 4) * (k : ℝ)) = Real.exp (-((3 / 4) * (k : ℝ))) := by congr 1; ring
          _ ≤ (((k : ℝ) / 4) ^ 3)⁻¹ := hinv
          _ = 64 / (k : ℝ) ^ 3 := by field_simp <;> ring
      calc (4 : ℝ) ^ k * Real.exp (-(9 / 4) * (k : ℝ))
          ≤ Real.exp ((3 / 2) * (k : ℝ)) * Real.exp (-(9 / 4) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right h4k (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-(3 / 4) * (k : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ 64 / (k : ℝ) ^ 3 := hexp_k
    calc _ ≤ (2 * Real.exp (2 * A0 / t) * Real.exp (-min (θ ^ 2 / t ^ 3) (1 / t) / 20000)) *
            (100 * (4 : ℝ) ^ k / t) := mul_le_mul hP_b hdK (norm_nonneg _) (by positivity)
      _ ≤ (2 * Real.exp (2 * A0 / t) * (Real.exp (-(9 / 4) * (k : ℝ)) * s ^ 20)) *
            (100 * (4 : ℝ) ^ k / t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_split (by positivity)) (by positivity)
      _ = 200 * ((4 : ℝ) ^ k * Real.exp (-(9 / 4) * (k : ℝ))) * (s ^ 20 / t) * Real.exp (2 * A0 / t) := by ring
      _ ≤ 200 * (64 / (k : ℝ) ^ 3) * (s ^ 20 / t) * Real.exp (2 * A0 / t) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
          linarith [h4k_kill]
      _ = 12800 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t) := by unfold t; field_simp <;> ring
  have hMin1 : ‖∫ θ in (-Real.pi)..(-θ0), g θ‖ ≤ 51200 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 12800 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t))
      (a := -Real.pi) (b := -θ0) (f := g) fun θ hθ => by
        rw [Set.uIoc_of_le (by linarith)] at hθ
        exact hMin_pt θ (by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.2])
          (by rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.1])
    have hlen : |-θ0 - -Real.pi| ≤ 4 := by rw [abs_of_nonneg (by linarith)]; linarith [Real.pi_lt_four]
    calc ‖∫ θ in (-Real.pi)..(-θ0), g θ‖
        ≤ (12800 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t)) * |-θ0 - -Real.pi| := hb
      _ ≤ (12800 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t)) * 4 :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = 51200 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t) := by ring
  have hMin2 : ‖∫ θ in θ0..Real.pi, g θ‖ ≤ 51200 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 12800 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t))
      (a := θ0) (b := Real.pi) (f := g) fun θ hθ => by
        rw [Set.uIoc_of_le hθ0_le_pi] at hθ
        exact hMin_pt θ (by rw [abs_of_pos (lt_trans hθ0_pos hθ.1)]; exact le_of_lt hθ.1)
          (by rw [abs_of_pos (lt_trans hθ0_pos hθ.1)]; exact hθ.2)
    have hlen : |Real.pi - θ0| ≤ 4 := by rw [abs_of_nonneg (by linarith)]; linarith [Real.pi_lt_four]
    calc ‖∫ θ in θ0..Real.pi, g θ‖
        ≤ (12800 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t)) * |Real.pi - θ0| := hb
      _ ≤ (12800 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t)) * 4 :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = 51200 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t) := by ring
  -- Combine Major + Minor and divide by (2π) * q(n)
  rw [integral_split_symm (le_of_lt hθ0_pos) hθ0_le_pi hg_cont, norm_mul, norm_inv,
    Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
  have hsum : ‖(∫ θ in (-θ0)..θ0, g θ) + (∫ θ in (-Real.pi)..(-θ0), g θ) +
      (∫ θ in θ0..Real.pi, g θ)‖ ≤ 2 * (10 : ℝ) ^ 20 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t) := by
    have s1 := norm_add_le
      ((∫ θ in (-θ0)..θ0, g θ) + (∫ θ in (-Real.pi)..(-θ0), g θ))
      (∫ θ in θ0..Real.pi, g θ)
    have s2 := norm_add_le (∫ θ in (-θ0)..θ0, g θ) (∫ θ in (-Real.pi)..(-θ0), g θ)
    have h10 : (102400 : ℝ) ≤ (10 : ℝ) ^ 20 := by norm_num
    have hnn : 0 ≤ 1 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t) := by positivity
    have hmul := mul_le_mul_of_nonneg_right h10 hnn
    linarith only [s1, s2, hmul, hMaj, hMin1, hMin2,
      show (10 : ℝ) ^ 20 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t) =
        (10 : ℝ) ^ 20 * (1 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t)) by ring,
      show 51200 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t) =
        51200 * (1 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t)) by ring,
      show 2 * (10 : ℝ) ^ 20 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t) =
        2 * ((10 : ℝ) ^ 20 * (1 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t))) by ring]
  have h2pi : (2 * Real.pi)⁻¹ ≤ 1 / 6 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  have hnum : (2 * Real.pi)⁻¹ * ‖(∫ θ in (-θ0)..θ0, g θ) + (∫ θ in (-Real.pi)..(-θ0), g θ) +
      (∫ θ in θ0..Real.pi, g θ)‖ ≤ (10 : ℝ) ^ 20 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t) := by
    calc _ ≤ (1 / 6) * (2 * (10 : ℝ) ^ 20 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t)) :=
          mul_le_mul h2pi hsum (norm_nonneg _) (by norm_num)
      _ = (1 / 3) * ((10 : ℝ) ^ 20 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t)) := by ring
      _ ≤ (10 : ℝ) ^ 20 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t) := by
          have hnn : 0 ≤ (10 : ℝ) ^ 20 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t) := by positivity
          linarith
  calc _ ≤ ((10 : ℝ) ^ 20 / (k : ℝ) ^ 3 * s ^ 12 * Real.exp (2 * A0 / t)) /
          ((1 / 32) * s ^ 12 * Real.exp (2 * A0 / t)) :=
        div_le_div₀ (by positivity) hnum (by positivity) hq_lo
    _ = 32 * (10 : ℝ) ^ 20 / (k : ℝ) ^ 3 := by field_simp <;> ring
    _ ≤ (10 : ℝ) ^ 22 / (k : ℝ) ^ 3 := by
        apply div_le_div_of_nonneg_right _ (by positivity); norm_num

end OddPartHooksQuZangConjectureFails.CompCAsympSaddle
