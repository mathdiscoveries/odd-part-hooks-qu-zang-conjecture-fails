/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.CompCAsympGrid
public import OddPartHooksQuZangConjectureFails.CompCAsymp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Major-arc expansion of `R_k(e^{-z}) - R_{k+1}(e^{-z})` (`CompCAsympRatio`)

Proves the uniform major-arc and minor-arc estimates for the Laurent remainder
`deltaK k q := (RH_cplx k q - RH_cplx (k + 1) q) - (Da/(1 - q) + De + Df*(1 - q))`
for odd `k ≥ 6`:
1. Elementary MVT Taylor bounds for `Complex.exp`, `fC(w) = (exp w + 1)⁻¹`, and
   `exp(-w)/(1 - exp(-w))`.
2. Cauchy derivative estimate `‖iteratedDeriv a fC w‖ ≤ a!` on `‖w‖ ≤ 1/4` via
   `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`, combined with 1D MVT
   induction on `fwdDiff` to bound `corrOp d z fC ((l+1)*z)`.
3. Uniform geometric tail bound for arms `a ≥ 6` (`‖∑_{a ∈ Ico 6 H} corrArm H a z‖ ≤ C * H^3 * ‖z‖^3`,
   proved as `norm_corrTail_le`) for `0 < z.re` and `‖z‖ ≤ 1 / (1000 * H)`.
4. Exact order-2 expansion of arms `a = 0..5` (`norm_corrH_taylor`) giving
   `‖corrH H z - (z + (2 * H - 11) * z^2)‖ ≤ C_corr * H^3 * ‖z‖^3` for `H ≥ 6`, `0 < z.re`
   and `‖z‖ ≤ 1 / (1000 * H)`.
5. On the major arc, telescoping of `refH k z - refH (k + 1) z` to 3 terms, whose coefficients are
   matched directly in `ℂ` with `DaC`, `DeC`, `DfC`; on the minor arc, a separate direct estimate.
   The two bounds are:
   - `norm_deltaK_major`: `‖deltaK k (exp (-z))‖ ≤ C_R * (k * ‖z‖^2 + k^3 * ‖z‖^3)` for
     odd `k ≥ 6`, `0 < z.re`, `‖z‖ ≤ 1 / (1000 * (k + 1))`.
   - `norm_deltaK_minor`: `‖deltaK k (exp (-t + I * θ))‖ ≤ C_4 * 4^k / t` for
     odd `k ≥ 6`, `0 < t ≤ 1`.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace OddPartHooksQuZangConjectureFails.CompCAsympRatio

open OddPartHooksQuZangConjectureFails
open OddPartHooksQuZangConjectureFails.CompCAsympGrid
open Finset Metric

/-! ## Section 1: Elementary Taylor bounds for `Complex.exp` and `exp(-w)/(1 - exp(-w))` -/

lemma norm_exp_le_three {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖Complex.exp w‖ ≤ 3 := by
  rw [Complex.norm_exp]
  have hre : w.re ≤ 1 := le_trans (Complex.re_le_norm w) hw
  have h1 : Real.exp w.re ≤ Real.exp 1 := Real.exp_le_exp.mpr hre
  have h2 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  linarith

private lemma mvt_origin {g : ℂ → ℂ} {r C : ℝ} {w : ℂ} (hw : ‖w‖ ≤ r)
    (hg : ∀ z ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ g z)
    (hC : ∀ z ∈ closedBall (0 : ℂ) r, ‖deriv g z‖ ≤ C)
    (hg0 : g 0 = 0) :
    ‖g w‖ ≤ C * ‖w‖ := by
  have h0mem : (0 : ℂ) ∈ closedBall (0 : ℂ) r := by
    simp only [mem_closedBall, dist_self]; linarith [norm_nonneg w]
  have hwmem : w ∈ closedBall (0 : ℂ) r := by
    simpa [mem_closedBall, dist_zero_right] using hw
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hg hC (convex_closedBall (0 : ℂ) r) h0mem hwmem
  simpa [hg0] using h

private lemma hasDerivAt_of_eq {f g : ℂ → ℂ} {v z : ℂ} (h : HasDerivAt f v z) (heq : ∀ u, f u = g u) :
    HasDerivAt g v z := by
  rwa [show f = g from funext heq] at h

lemma norm_exp_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖Complex.exp w - 1‖ ≤ 3 * ‖w‖ := by
  refine mvt_origin (g := fun z => Complex.exp z - 1) (r := 1) (C := 3) hw
    (fun z _ => (Complex.differentiableAt_exp).sub (differentiableAt_const 1))
    (fun z hz => ?_) (by simp)
  have hzn : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
  have hd : deriv (fun u : ℂ => Complex.exp u - 1) z = Complex.exp z := by
    exact ((Complex.hasDerivAt_exp z).sub_const (1 : ℂ)).deriv
  rw [hd]
  exact norm_exp_le_three hzn

lemma norm_exp_sub_linear_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - 1 - w‖ ≤ 3 * ‖w‖ ^ 2 := by
  have h := mvt_origin (g := fun z => Complex.exp z - 1 - z) (r := ‖w‖) (C := 3 * ‖w‖) le_rfl
    (fun z _ => ((Complex.differentiableAt_exp).sub (differentiableAt_const 1)).sub differentiableAt_id)
    (fun z hz => ?_) (by simp)
  · simpa [sq, mul_assoc] using h
  · have hzn : ‖z‖ ≤ ‖w‖ := by simpa [mem_closedBall, dist_zero_right] using hz
    have hd : deriv (fun u : ℂ => Complex.exp u - 1 - u) z = Complex.exp z - 1 := by
      have h0 := ((Complex.hasDerivAt_exp z).sub_const (1 : ℂ)).sub (hasDerivAt_id z)
      exact (hasDerivAt_of_eq h0 fun _ => rfl).deriv
    rw [hd]
    exact (norm_exp_sub_one_le (le_trans hzn hw)).trans (by nlinarith)

lemma norm_exp_sub_quad_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - 1 - w - w ^ 2 / 2‖ ≤ 3 * ‖w‖ ^ 3 := by
  have h := mvt_origin (g := fun z => Complex.exp z - 1 - z - z ^ 2 / 2)
    (r := ‖w‖) (C := 3 * ‖w‖ ^ 2) le_rfl
    (fun z _ => by fun_prop)
    (fun z hz => ?_) (by simp)
  · calc ‖Complex.exp w - 1 - w - w ^ 2 / 2‖ ≤ 3 * ‖w‖ ^ 2 * ‖w‖ := h
      _ = 3 * ‖w‖ ^ 3 := by ring
  · have hzn : ‖z‖ ≤ ‖w‖ := by simpa [mem_closedBall, dist_zero_right] using hz
    have hd : deriv (fun u : ℂ => Complex.exp u - 1 - u - u ^ 2 / 2) z = Complex.exp z - 1 - z := by
      have h1 : HasDerivAt (fun u : ℂ => u ^ 2 / 2) z z := by
        simpa [two_mul] using ((hasDerivAt_pow 2 z).div_const (2 : ℂ))
      have h0 := (((Complex.hasDerivAt_exp z).sub_const (1 : ℂ)).sub (hasDerivAt_id z)).sub h1
      exact (hasDerivAt_of_eq h0 fun _ => rfl).deriv
    rw [hd]
    have hsq : ‖z‖ ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [norm_nonneg z, norm_nonneg w]
    exact (norm_exp_sub_linear_le (le_trans hzn hw)).trans (by linarith)

lemma norm_exp_sub_cubic_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - 1 - w - w ^ 2 / 2 - w ^ 3 / 6‖ ≤ 3 * ‖w‖ ^ 4 := by
  have h := mvt_origin (g := fun z => Complex.exp z - 1 - z - z ^ 2 / 2 - z ^ 3 / 6)
    (r := ‖w‖) (C := 3 * ‖w‖ ^ 3) le_rfl
    (fun z _ => by fun_prop)
    (fun z hz => ?_) (by simp)
  · calc ‖Complex.exp w - 1 - w - w ^ 2 / 2 - w ^ 3 / 6‖ ≤ 3 * ‖w‖ ^ 3 * ‖w‖ := h
      _ = 3 * ‖w‖ ^ 4 := by ring
  · have hzn : ‖z‖ ≤ ‖w‖ := by simpa [mem_closedBall, dist_zero_right] using hz
    have hd : deriv (fun u : ℂ => Complex.exp u - 1 - u - u ^ 2 / 2 - u ^ 3 / 6) z =
        Complex.exp z - 1 - z - z ^ 2 / 2 := by
      have h1 : HasDerivAt (fun u : ℂ => u ^ 2 / 2) z z := by
        simpa [two_mul] using ((hasDerivAt_pow 2 z).div_const (2 : ℂ))
      have h2 : HasDerivAt (fun u : ℂ => u ^ 3 / 6) (z ^ 2 / 2) z := by
        have := ((hasDerivAt_pow 3 z).div_const (6 : ℂ))
        convert this using 1; ring
      have h0 := ((((Complex.hasDerivAt_exp z).sub_const (1 : ℂ)).sub (hasDerivAt_id z)).sub h1).sub h2
      exact (hasDerivAt_of_eq h0 fun _ => rfl).deriv
    rw [hd]
    have hcu : ‖z‖ ^ 3 ≤ ‖w‖ ^ 3 := pow_le_pow_left₀ (norm_nonneg z) hzn 3
    exact (norm_exp_sub_quad_le (le_trans hzn hw)).trans (by linarith)

lemma norm_exp_sub_quartic_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.exp w - 1 - w - w ^ 2 / 2 - w ^ 3 / 6 - w ^ 4 / 24‖ ≤ 3 * ‖w‖ ^ 5 := by
  have h := mvt_origin
    (g := fun z => Complex.exp z - 1 - z - z ^ 2 / 2 - z ^ 3 / 6 - z ^ 4 / 24)
    (r := ‖w‖) (C := 3 * ‖w‖ ^ 4) le_rfl
    (fun z _ => by fun_prop)
    (fun z hz => ?_) (by simp)
  · calc ‖Complex.exp w - 1 - w - w ^ 2 / 2 - w ^ 3 / 6 - w ^ 4 / 24‖ ≤ 3 * ‖w‖ ^ 4 * ‖w‖ := h
      _ = 3 * ‖w‖ ^ 5 := by ring
  · have hzn : ‖z‖ ≤ ‖w‖ := by simpa [mem_closedBall, dist_zero_right] using hz
    have hd : deriv (fun u : ℂ => Complex.exp u - 1 - u - u ^ 2 / 2 - u ^ 3 / 6 - u ^ 4 / 24) z =
        Complex.exp z - 1 - z - z ^ 2 / 2 - z ^ 3 / 6 := by
      have h1 : HasDerivAt (fun u : ℂ => u ^ 2 / 2) z z := by
        simpa [two_mul] using ((hasDerivAt_pow 2 z).div_const (2 : ℂ))
      have h2 : HasDerivAt (fun u : ℂ => u ^ 3 / 6) (z ^ 2 / 2) z := by
        have := ((hasDerivAt_pow 3 z).div_const (6 : ℂ))
        convert this using 1; ring
      have h3 : HasDerivAt (fun u : ℂ => u ^ 4 / 24) (z ^ 3 / 6) z := by
        have := ((hasDerivAt_pow 4 z).div_const (24 : ℂ))
        convert this using 1; ring
      have h0 := (((((Complex.hasDerivAt_exp z).sub_const (1 : ℂ)).sub (hasDerivAt_id z)).sub h1).sub h2).sub h3
      exact (hasDerivAt_of_eq h0 fun _ => rfl).deriv
    rw [hd]
    have h4 : ‖z‖ ^ 4 ≤ ‖w‖ ^ 4 := pow_le_pow_left₀ (norm_nonneg z) hzn 4
    exact (norm_exp_sub_cubic_le (le_trans hzn hw)).trans (by linarith)

/-- Laurent expansion of `e^{-w}/(1 - e^{-w})` on `0 < ‖w‖ ≤ 1/4`. -/
lemma norm_exp_div_one_sub_exp_taylor {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ ≤ 1 / 4) :
    ‖Complex.exp (-w) / (1 - Complex.exp (-w)) - (1 / w - 1 / 2 + w / 12)‖ ≤ 30 * ‖w‖ ^ 3 := by
  have hwn : ‖-w‖ ≤ 1 := by rw [norm_neg]; linarith
  have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  -- Lower bound ‖1 - exp (-w)‖ ≥ (1/4) * ‖w‖
  have hden_ge : ‖w‖ / 4 ≤ ‖1 - Complex.exp (-w)‖ := by
    have h1 := norm_exp_sub_linear_le hwn
    rw [norm_neg] at h1
    have hrew : 1 - Complex.exp (-w) = w - (Complex.exp (-w) - 1 - (-w)) := by ring
    rw [hrew]
    have htri := norm_sub_norm_le w (Complex.exp (-w) - 1 - (-w))
    have h3 : 3 * ‖w‖ ^ 2 ≤ 3 / 4 * ‖w‖ := by nlinarith
    linarith
  have hden_ne : 1 - Complex.exp (-w) ≠ 0 := by
    intro h; rw [h, norm_zero] at hden_ge; linarith
  -- Write remainder as numerator / (w * (1 - exp (-w)))
  set r4 := Complex.exp (-w) - 1 - (-w) - (-w) ^ 2 / 2 - (-w) ^ 3 / 6 - (-w) ^ 4 / 24
  have hr4 : ‖r4‖ ≤ 3 * ‖w‖ ^ 5 := by
    have h := norm_exp_sub_quartic_le hwn
    rwa [norm_neg] at h
  have hident :
      Complex.exp (-w) / (1 - Complex.exp (-w)) - (1 / w - 1 / 2 + w / 12) =
        ((1 + w / 2 + w ^ 2 / 12) * r4 + w ^ 5 / 144 + w ^ 6 / 288) / (w * (1 - Complex.exp (-w))) := by
    have hexp : Complex.exp (-w) = 1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24 + r4 := by
      unfold r4; ring
    field_simp
    rw [hexp]
    ring
  rw [hident, norm_div, norm_mul]
  have hcoeff : ‖(1 : ℂ) + w / 2 + w ^ 2 / 12‖ ≤ 2 := by
    have h1 : ‖w / 2‖ ≤ 1 / 8 := by rw [norm_div, Complex.norm_ofNat]; linarith
    have h2 : ‖w ^ 2 / 12‖ ≤ 1 / 192 := by
      rw [norm_div, norm_pow, Complex.norm_ofNat]; nlinarith
    calc ‖(1 : ℂ) + w / 2 + w ^ 2 / 12‖
        ≤ ‖(1 : ℂ) + w / 2‖ + ‖w ^ 2 / 12‖ := norm_add_le _ _
      _ ≤ ‖(1 : ℂ)‖ + ‖w / 2‖ + ‖w ^ 2 / 12‖ := by linarith [norm_add_le (1 : ℂ) (w / 2)]
      _ ≤ 1 + 1 / 8 + 1 / 192 := by simp only [norm_one]; linarith
      _ ≤ 2 := by norm_num
  have hnum : ‖(1 + w / 2 + w ^ 2 / 12) * r4 + w ^ 5 / 144 + w ^ 6 / 288‖ ≤ 7 * ‖w‖ ^ 5 := by
    have hA : ‖(1 + w / 2 + w ^ 2 / 12) * r4‖ ≤ 6 * ‖w‖ ^ 5 := by
      rw [norm_mul]
      nlinarith [norm_nonneg r4, norm_nonneg (1 + w / 2 + w ^ 2 / 12)]
    have hB : ‖w ^ 5 / 144‖ ≤ ‖w‖ ^ 5 / 144 := by rw [norm_div, norm_pow, Complex.norm_ofNat]
    have hC : ‖w ^ 6 / 288‖ ≤ ‖w‖ ^ 5 / 288 := by
      rw [norm_div, norm_pow, Complex.norm_ofNat]
      have : ‖w‖ ^ 6 ≤ ‖w‖ ^ 5 := by
        rw [pow_succ]; nlinarith [pow_nonneg (norm_nonneg w) 5]
      linarith
    have htri1 := norm_add_le ((1 + w / 2 + w ^ 2 / 12) * r4 + w ^ 5 / 144) (w ^ 6 / 288)
    have htri2 := norm_add_le ((1 + w / 2 + w ^ 2 / 12) * r4) (w ^ 5 / 144)
    have hw5 : 0 ≤ ‖w‖ ^ 5 := by positivity
    linarith
  have hden2 : ‖w‖ ^ 2 / 4 ≤ ‖w‖ * ‖1 - Complex.exp (-w)‖ := by nlinarith
  calc ‖(1 + w / 2 + w ^ 2 / 12) * r4 + w ^ 5 / 144 + w ^ 6 / 288‖ / (‖w‖ * ‖1 - Complex.exp (-w)‖)
      ≤ (7 * ‖w‖ ^ 5) / (‖w‖ ^ 2 / 4) := div_le_div₀ (by positivity) hnum (by positivity) hden2
    _ = 28 * ‖w‖ ^ 3 := by field_simp; ring
    _ ≤ 30 * ‖w‖ ^ 3 := by nlinarith [pow_nonneg (norm_nonneg w) 3]

lemma norm_one_div_one_sub_exp_taylor {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1 / 4) :
    ‖1 / (1 - Complex.exp (-z)) - (1 / z + 1 / 2 + z / 12)‖ ≤ 30 * ‖z‖ ^ 3 := by
  have h1 : 1 - Complex.exp (-z) ≠ 0 := by
    have hwn : ‖-z‖ ≤ 1 := by rw [norm_neg]; linarith
    have h := norm_exp_sub_linear_le hwn
    rw [norm_neg] at h
    intro heq
    have hrew : 1 - Complex.exp (-z) = z - (Complex.exp (-z) - 1 - (-z)) := by ring
    rw [heq] at hrew
    have hz_eq : z = Complex.exp (-z) - 1 - (-z) := by linear_combination -hrew
    have : ‖z‖ = ‖Complex.exp (-z) - 1 - (-z)‖ := congrArg norm hz_eq
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    nlinarith
  have heq : 1 / (1 - Complex.exp (-z)) - (1 / z + 1 / 2 + z / 12) =
      Complex.exp (-z) / (1 - Complex.exp (-z)) - (1 / z - 1 / 2 + z / 12) := by
    field_simp; ring
  rw [heq]
  exact norm_exp_div_one_sub_exp_taylor hz0 hz

/-! ## Section 2: Cauchy derivative bounds for `fC(w) = (exp w + 1)⁻¹` and `fwdDiff` -/

lemma exp_add_one_re_ge_one {w : ℂ} (hw : |w.im| ≤ 3 / 2) : 1 ≤ (Complex.exp w + 1).re := by
  rw [Complex.add_re, Complex.one_re, Complex.exp_re]
  have hpi : (3 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hcos : 0 ≤ Real.cos w.im := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> linarith [(abs_le.mp hw).1, (abs_le.mp hw).2]
  have hexp : 0 ≤ Real.exp w.re := le_of_lt (Real.exp_pos _)
  nlinarith

lemma exp_add_one_ne_zero {w : ℂ} (hw : |w.im| ≤ 3 / 2) : Complex.exp w + 1 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  rw [Complex.zero_re] at hre
  linarith [exp_add_one_re_ge_one hw]

lemma norm_fC_le_one {w : ℂ} (hw : |w.im| ≤ 3 / 2) : ‖fC w‖ ≤ 1 := by
  unfold fC
  rw [norm_inv]
  have hge : 1 ≤ ‖Complex.exp w + 1‖ :=
    le_trans (exp_add_one_re_ge_one hw) (Complex.re_le_norm _)
  exact inv_le_one_of_one_le₀ hge

lemma differentiableAt_fC {w : ℂ} (hw : |w.im| ≤ 3 / 2) : DifferentiableAt ℂ fC w := by
  unfold fC
  exact ((Complex.differentiableAt_exp).add (differentiableAt_const 1)).inv (exp_add_one_ne_zero hw)

lemma norm_iteratedDeriv_fC_le (a : Nat) {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    ‖iteratedDeriv a fC w‖ ≤ (a.factorial : ℝ) := by
  have hball : ∀ z ∈ closedBall w 1, |z.im| ≤ 3 / 2 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hzn : ‖z‖ ≤ 5 / 4 := by
      calc ‖z‖ = ‖(z - w) + w‖ := by ring_nf
        _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
        _ ≤ 1 + 1 / 4 := by linarith
        _ = 5 / 4 := by norm_num
    exact le_trans (Complex.abs_im_le_norm z) (by linarith)
  have hdiff : DiffContOnCl ℂ fC (ball w 1) := by
    refine ⟨fun z hz => (differentiableAt_fC (hball z (ball_subset_closedBall hz))).differentiableWithinAt, ?_⟩
    rw [closure_ball w (by norm_num)]
    exact fun z hz => (differentiableAt_fC (hball z hz)).continuousAt.continuousWithinAt
  have hC : ∀ z ∈ sphere w 1, ‖fC z‖ ≤ 1 :=
    fun z hz => norm_fC_le_one (hball z (sphere_subset_closedBall hz))
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le a (by norm_num : (0 : ℝ) < 1) hdiff hC
  simpa using hcauchy

/-- Forward difference `(fwdDiff z g) s = g s - g (s + z)`. -/
def fwdDiff (z : ℂ) (g : ℂ → ℂ) (s : ℂ) : ℂ := g s - g (s + z)

/-- Shift operator `(shiftOp z g) s = g (s + z)`. -/
def shiftOp (z : ℂ) (g : ℂ → ℂ) (s : ℂ) : ℂ := g (s + z)

lemma deriv_fwdDiff {z s : ℂ} {g : ℂ → ℂ}
    (h1 : DifferentiableAt ℂ g s) (h2 : DifferentiableAt ℂ g (s + z)) :
    deriv (fwdDiff z g) s = fwdDiff z (deriv g) s := by
  have hd1 : HasDerivAt g (deriv g s) s := h1.hasDerivAt
  have hd2 : HasDerivAt (fun u => g (u + z)) (deriv g (s + z)) s := by
    have hcomp := h2.hasDerivAt.comp s ((hasDerivAt_id s).add_const z)
    rw [mul_one] at hcomp
    exact hasDerivAt_of_eq hcomp fun u => rfl
  exact (hasDerivAt_of_eq (hd1.sub hd2) fun u => rfl).deriv

lemma differentiableAt_fwdDiff_iter (z : ℂ) : ∀ (a : Nat) (g : ℂ → ℂ) (s : ℂ),
    (∀ j ≤ a, DifferentiableAt ℂ g (s + (j : ℂ) * z)) →
    DifferentiableAt ℂ ((fwdDiff z)^[a] g) s
  | 0, g, s, h => by simpa using h 0 le_rfl
  | a + 1, g, s, h => by
    rw [Function.iterate_succ_apply']
    have h1 := differentiableAt_fwdDiff_iter z a g s (fun j hj => h j (by omega))
    have h2 : DifferentiableAt ℂ (fun u => ((fwdDiff z)^[a] g) (u + z)) s := by
      have ha := differentiableAt_fwdDiff_iter z a g (s + z) (fun j hj => by
        have := h (j + 1) (by omega)
        convert this using 1; push_cast; ring)
      exact ha.comp s (differentiableAt_id.add (differentiableAt_const z))
    exact h1.sub h2

lemma deriv_fwdDiff_iter (z : ℂ) : ∀ (a : Nat) (g : ℂ → ℂ) (s : ℂ),
    (∀ j ≤ a, DifferentiableAt ℂ g (s + (j : ℂ) * z)) →
    deriv ((fwdDiff z)^[a] g) s = ((fwdDiff z)^[a] (deriv g)) s
  | 0, _, _, _ => rfl
  | a + 1, g, s, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 := differentiableAt_fwdDiff_iter z a g s (fun j hj => h j (by omega))
    have h2 := differentiableAt_fwdDiff_iter z a g (s + z) (fun j hj => by
      have := h (j + 1) (by omega)
      convert this using 1; push_cast; ring)
    rw [deriv_fwdDiff h1 h2]
    change deriv ((fwdDiff z)^[a] g) s - deriv ((fwdDiff z)^[a] g) (s + z) =
      ((fwdDiff z)^[a] (deriv g)) s - ((fwdDiff z)^[a] (deriv g)) (s + z)
    rw [deriv_fwdDiff_iter z a g s (fun j hj => h j (by omega)),
      deriv_fwdDiff_iter z a g (s + z) (fun j hj => by
        have := h (j + 1) (by omega)
        convert this using 1; push_cast; ring)]

/-- Iterated MVT bound on `(fwdDiff z)^[a] g s`: if `g` is holomorphic on `closedBall 0 R`
with `‖iteratedDeriv a g w‖ ≤ M` there and `‖s‖ + a * ‖z‖ ≤ R`, then `‖(fwdDiff z)^[a] g s‖ ≤ M * ‖z‖^a`. -/
lemma norm_fwdDiff_iter_le (z : ℂ) : ∀ (a : Nat) (g : ℂ → ℂ) (R M : ℝ),
    (∀ m ≤ a, ∀ w ∈ closedBall (0 : ℂ) R, DifferentiableAt ℂ (iteratedDeriv m g) w) →
    (∀ w ∈ closedBall (0 : ℂ) R, ‖iteratedDeriv a g w‖ ≤ M) →
    ∀ s : ℂ, ‖s‖ + (a : ℝ) * ‖z‖ ≤ R →
    ‖((fwdDiff z)^[a] g) s‖ ≤ M * ‖z‖ ^ a
  | 0, g, R, M, _, hM, s, hs => by
    simp only [Function.iterate_zero_apply, pow_zero, mul_one]
    have hsm : s ∈ closedBall (0 : ℂ) R := by
      simp only [mem_closedBall, dist_zero_right]
      simp only [Nat.cast_zero, zero_mul, add_zero] at hs
      exact hs
    simpa [iteratedDeriv_zero] using hM s hsm
  | a + 1, g, R, M, hdiff, hM, s, hs => by
    rw [Function.iterate_succ_apply']
    unfold fwdDiff
    -- Apply MVT on closedBall 0 (R - a * ‖z‖) to h = (fwdDiff z)^[a] g between s + z and s
    set R' := R - (a : ℝ) * ‖z‖
    have hs_mem : s ∈ closedBall (0 : ℂ) R' := by
      simp only [mem_closedBall, dist_zero_right, R']
      push_cast at hs; linarith [norm_nonneg z]
    have hsz_mem : s + z ∈ closedBall (0 : ℂ) R' := by
      simp only [mem_closedBall, dist_zero_right, R']
      have htri : ‖s + z‖ ≤ ‖s‖ + ‖z‖ := norm_add_le s z
      push_cast at hs; linarith
    have hmem_shift : ∀ w ∈ closedBall (0 : ℂ) R', ∀ j ≤ a, w + (j : ℂ) * z ∈ closedBall (0 : ℂ) R := by
      intro w hw j hj
      simp only [mem_closedBall, dist_zero_right, R'] at hw ⊢
      have hjR : (j : ℝ) ≤ (a : ℝ) := by exact_mod_cast hj
      calc ‖w + (j : ℂ) * z‖ ≤ ‖w‖ + ‖(j : ℂ) * z‖ := norm_add_le _ _
        _ = ‖w‖ + (j : ℝ) * ‖z‖ := by rw [norm_mul, Complex.norm_natCast]
        _ ≤ (R - (a : ℝ) * ‖z‖) + (a : ℝ) * ‖z‖ := by nlinarith [norm_nonneg z]
        _ = R := by ring
    have hh_diff : ∀ w ∈ closedBall (0 : ℂ) R', DifferentiableAt ℂ ((fwdDiff z)^[a] g) w := by
      intro w hw
      exact differentiableAt_fwdDiff_iter z a g w (fun j hj => by
        have := hdiff 0 (by omega) (w + (j : ℂ) * z) (hmem_shift w hw j hj)
        simpa [iteratedDeriv_zero] using this)
    have hh_deriv_bound : ∀ w ∈ closedBall (0 : ℂ) R', ‖deriv ((fwdDiff z)^[a] g) w‖ ≤ M * ‖z‖ ^ a := by
      intro w hw
      rw [deriv_fwdDiff_iter z a g w (fun j hj => by
        have := hdiff 0 (by omega) (w + (j : ℂ) * z) (hmem_shift w hw j hj)
        simpa [iteratedDeriv_zero] using this)]
      have hdiff' : ∀ m ≤ a, ∀ u ∈ closedBall (0 : ℂ) R, DifferentiableAt ℂ (iteratedDeriv m (deriv g)) u := by
        intro m hm u hu
        have := hdiff (m + 1) (by omega) u hu
        rwa [iteratedDeriv_succ'] at this
      have hM' : ∀ u ∈ closedBall (0 : ℂ) R, ‖iteratedDeriv a (deriv g) u‖ ≤ M := by
        intro u hu
        have := hM u hu
        rwa [iteratedDeriv_succ'] at this
      have hwR : ‖w‖ + (a : ℝ) * ‖z‖ ≤ R := by
        simp only [mem_closedBall, dist_zero_right, R'] at hw; linarith
      exact norm_fwdDiff_iter_le z a (deriv g) R M hdiff' hM' w hwR
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hh_diff hh_deriv_bound
      (convex_closedBall (0 : ℂ) R') hsz_mem hs_mem
    have hdist : ‖s - (s + z)‖ = ‖z‖ := by
      rw [show s - (s + z) = -z by ring, norm_neg]
    rw [hdist] at hmvt
    calc ‖((fwdDiff z)^[a] g) s - ((fwdDiff z)^[a] g) (s + z)‖ ≤ M * ‖z‖ ^ a * ‖z‖ := hmvt
      _ = M * ‖z‖ ^ (a + 1) := by rw [pow_succ]; ring

lemma differentiableAt_iteratedDeriv_fC (m : Nat) {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    DifferentiableAt ℂ (iteratedDeriv m fC) w := by
  have hopen : IsOpen (ball (0 : ℂ) (1 / 2)) := isOpen_ball
  have hdiff : DifferentiableOn ℂ fC (ball (0 : ℂ) (1 / 2)) := by
    intro u hu
    rw [mem_ball_zero_iff] at hu
    have him : |u.im| ≤ 3 / 2 := le_trans (Complex.abs_im_le_norm u) (by linarith)
    exact (differentiableAt_fC him).differentiableWithinAt
  have hcd : ContDiffOn ℂ (m + 1 : Nat) fC (ball (0 : ℂ) (1 / 2)) :=
    hdiff.contDiffOn hopen
  have hdm : DifferentiableOn ℂ (iteratedDerivWithin m fC (ball (0 : ℂ) (1 / 2))) (ball (0 : ℂ) (1 / 2)) :=
    hcd.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self m) hopen.uniqueDiffOn
  have hwmem : w ∈ ball (0 : ℂ) (1 / 2) := by
    rw [mem_ball_zero_iff]; linarith
  have hdw : DifferentiableAt ℂ (iteratedDerivWithin m fC (ball (0 : ℂ) (1 / 2))) w :=
    (hdm w hwmem).differentiableAt (hopen.mem_nhds hwmem)
  have hev : iteratedDerivWithin m fC (ball (0 : ℂ) (1 / 2)) =ᶠ[nhds w] iteratedDeriv m fC := by
    filter_upwards [hopen.mem_nhds hwmem] with u hu
    exact iteratedDerivWithin_of_isOpen hopen hu
  exact hdw.congr_of_eventuallyEq hev.symm

lemma norm_fwdDiff_iter_fC_le (a : Nat) {z s : ℂ} (hs : ‖s‖ + (a : ℝ) * ‖z‖ ≤ 1 / 4) :
    ‖((fwdDiff z)^[a] fC) s‖ ≤ (a.factorial : ℝ) * ‖z‖ ^ a :=
  norm_fwdDiff_iter_le z a fC (1 / 4) (a.factorial : ℝ)
    (fun m _ w hw => differentiableAt_iteratedDeriv_fC m (by simpa [mem_closedBall, dist_zero_right] using hw))
    (fun w hw => norm_iteratedDeriv_fC_le a (by simpa [mem_closedBall, dist_zero_right] using hw))
    s hs

/-! ## Section 3: Bounding `corrOp` and tail arms `a ≥ 6` -/

lemma fwdDiff_shift_comm (z : ℂ) (g : ℂ → ℂ) :
    ∀ a s, ((fwdDiff z)^[a] (shiftOp z g)) s = ((fwdDiff z)^[a] g) (s + z)
  | 0, _ => rfl
  | a + 1, s => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change ((fwdDiff z)^[a] (shiftOp z g)) s - ((fwdDiff z)^[a] (shiftOp z g)) (s + z) =
      ((fwdDiff z)^[a] g) (s + z) - ((fwdDiff z)^[a] g) (s + z + z)
    rw [fwdDiff_shift_comm z g a s, fwdDiff_shift_comm z g a (s + z)]

private lemma corrOp_succ (d : Nat) (z : ℂ) (g : ℂ → ℂ) (s : ℂ) :
    corrOp (d + 1) z g s = corrOp d z g s - Complex.exp (-2 * (d : ℂ) * z) * corrOp d z g (s + z) := rfl

/-- Direct recursive bound on `corrOp d z g` via splitting `I - e^{-2iz} S_z = fwdDiff z + (1 - e^{-2iz}) S_z`:
by induction on `d ≤ D` with `D` fixed, for `2 * D * ‖z‖ ≤ 1` and `‖s‖ + d * ‖z‖ ≤ 1 / 4`,
`‖corrOp d z fC s‖ ≤ ∑_{j ≤ d} d.choose j * (6 * D)^j * (d - j)! * ‖z‖^d`. -/
lemma norm_corrOp_fC_le (D : Nat) {z : ℂ} (hDz : 2 * (D : ℝ) * ‖z‖ ≤ 1) :
    ∀ (d : Nat), d ≤ D → ∀ (s : ℂ), ‖s‖ + (d : ℝ) * ‖z‖ ≤ 1 / 4 →
      ‖corrOp d z fC s‖ ≤
        ∑ j ∈ range (d + 1), (d.choose j : ℝ) * (6 * (D : ℝ)) ^ j * ((d - j).factorial : ℝ) * ‖z‖ ^ d := by
  -- Stronger inductive form for `(fwdDiff z)^[a] fC` so we never expand subsets!
  suffices hgen : ∀ (d : Nat), d ≤ D → ∀ (a : Nat) (s : ℂ),
      ‖s‖ + ((d + a : Nat) : ℝ) * ‖z‖ ≤ 1 / 4 →
      ‖corrOp d z ((fwdDiff z)^[a] fC) s‖ ≤
        ∑ j ∈ range (d + 1), (d.choose j : ℝ) * (6 * (D : ℝ)) ^ j * ((d - j + a).factorial : ℝ) * ‖z‖ ^ (d + a) by
    intro d hd s hs
    have := hgen d hd 0 s (by simpa using hs)
    simpa using this
  intro d
  induction d with
  | zero =>
    intro _ a s hs
    simp only [corrOp, range_one, sum_singleton, Nat.choose_self, Nat.cast_one, pow_zero, mul_one,
      one_mul, Nat.sub_zero, zero_add]
    exact norm_fwdDiff_iter_fC_le a (by simpa using hs)
  | succ d ih =>
    intro hd a s hs
    -- corrOp (d+1) z g s = corrOp d z (fwdDiff z g) s + (1 - exp (-2 d z)) * corrOp d z g (s + z)
    have hsplit : corrOp (d + 1) z ((fwdDiff z)^[a] fC) s =
        corrOp d z ((fwdDiff z)^[a + 1] fC) s +
          (1 - Complex.exp (-2 * (d : ℂ) * z)) * corrOp d z ((fwdDiff z)^[a] fC) (s + z) := by
      -- Prove linearity of corrOp d z: corrOp d z (g - h) = corrOp d z g - corrOp d z h
      have hcorr_fwd : ∀ m (g : ℂ → ℂ) (u : ℂ),
          corrOp m z (fwdDiff z g) u = corrOp m z g u - corrOp m z g (u + z) := by
        intro m
        induction m with
        | zero => intro g u; rfl
        | succ m ihm =>
          intro g u
          rw [corrOp_succ, corrOp_succ, corrOp_succ, ihm g u, ihm g (u + z)]
          ring
      rw [corrOp_succ, Function.iterate_succ_apply', hcorr_fwd d ((fwdDiff z)^[a] fC) s]
      ring
    rw [hsplit]
    have h1 := ih (by omega) (a + 1) s (by
      have : ((d + (a + 1) : Nat) : ℝ) = ((d + 1 + a : Nat) : ℝ) := by push_cast; ring
      rwa [this])
    have h2 := ih (by omega) a (s + z) (by
      have htri : ‖s + z‖ ≤ ‖s‖ + ‖z‖ := norm_add_le s z
      have hcast : ((d + 1 + a : Nat) : ℝ) = ((d + a : Nat) : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hs
      linarith)
    have hexp_b : ‖1 - Complex.exp (-2 * (d : ℂ) * z)‖ ≤ 6 * (D : ℝ) * ‖z‖ := by
      have harg : ‖-2 * (d : ℂ) * z‖ ≤ 1 := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_natCast]
        have hdD : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show d ≤ D by omega)
        nlinarith [norm_nonneg z]
      rw [← norm_neg, neg_sub]
      calc ‖Complex.exp (-2 * (d : ℂ) * z) - 1‖ ≤ 3 * ‖-2 * (d : ℂ) * z‖ := norm_exp_sub_one_le harg
        _ = 6 * (d : ℝ) * ‖z‖ := by
            rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_natCast]; ring
        _ ≤ 6 * (D : ℝ) * ‖z‖ := by
            have hdD : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show d ≤ D by omega)
            nlinarith [norm_nonneg z]
    have hterm2 : ‖(1 - Complex.exp (-2 * (d : ℂ) * z)) * corrOp d z ((fwdDiff z)^[a] fC) (s + z)‖ ≤
        ∑ j ∈ range (d + 1), (d.choose j : ℝ) * (6 * (D : ℝ)) ^ (j + 1) *
          ((d - j + a).factorial : ℝ) * ‖z‖ ^ (d + 1 + a) := by
      rw [norm_mul]
      calc ‖1 - Complex.exp (-2 * (d : ℂ) * z)‖ * ‖corrOp d z ((fwdDiff z)^[a] fC) (s + z)‖
          ≤ (6 * (D : ℝ) * ‖z‖) *
              ∑ j ∈ range (d + 1), (d.choose j : ℝ) * (6 * (D : ℝ)) ^ j *
                ((d - j + a).factorial : ℝ) * ‖z‖ ^ (d + a) := by
            exact mul_le_mul hexp_b h2 (norm_nonneg _) (by positivity)
        _ = ∑ j ∈ range (d + 1), (d.choose j : ℝ) * (6 * (D : ℝ)) ^ (j + 1) *
              ((d - j + a).factorial : ℝ) * ‖z‖ ^ (d + 1 + a) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [pow_succ (6 * (D : ℝ)) j, show d + 1 + a = (d + a) + 1 by omega, pow_succ ‖z‖ (d + a)]
            ring
    calc ‖corrOp d z ((fwdDiff z)^[a + 1] fC) s +
            (1 - Complex.exp (-2 * (d : ℂ) * z)) * corrOp d z ((fwdDiff z)^[a] fC) (s + z)‖
        ≤ ‖corrOp d z ((fwdDiff z)^[a + 1] fC) s‖ +
            ‖(1 - Complex.exp (-2 * (d : ℂ) * z)) * corrOp d z ((fwdDiff z)^[a] fC) (s + z)‖ :=
          norm_add_le _ _
      _ ≤ (∑ j ∈ range (d + 1), (d.choose j : ℝ) * (6 * (D : ℝ)) ^ j *
            ((d - j + (a + 1)).factorial : ℝ) * ‖z‖ ^ (d + (a + 1))) +
          (∑ j ∈ range (d + 1), (d.choose j : ℝ) * (6 * (D : ℝ)) ^ (j + 1) *
            ((d - j + a).factorial : ℝ) * ‖z‖ ^ (d + 1 + a)) := add_le_add h1 hterm2
      _ = ∑ j ∈ range (d + 2), ((d + 1).choose j : ℝ) * (6 * (D : ℝ)) ^ j *
            ((d + 1 - j + a).factorial : ℝ) * ‖z‖ ^ (d + 1 + a) := by
          -- Pascal identity: split first sum at j = 0, second sum at j = d, RHS at j = 0 and j = d + 1
          conv_lhs => arg 1; rw [Finset.sum_range_succ']
          conv_lhs => arg 2; rw [Finset.sum_range_succ]
          conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
          simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, one_mul,
            Nat.sub_zero, Nat.sub_self, zero_add]
          rw [show d + (a + 1) = d + 1 + a by omega]
          have hmid :
              (∑ j ∈ range d, (d.choose (j + 1) : ℝ) * (6 * (D : ℝ)) ^ (j + 1) *
                ((d - (j + 1) + (a + 1)).factorial : ℝ) * ‖z‖ ^ (d + 1 + a)) +
              (∑ j ∈ range d, (d.choose j : ℝ) * (6 * (D : ℝ)) ^ (j + 1) *
                ((d - j + a).factorial : ℝ) * ‖z‖ ^ (d + 1 + a)) =
              ∑ j ∈ range d, ((d + 1).choose (j + 1) : ℝ) * (6 * (D : ℝ)) ^ (j + 1) *
                ((d + 1 - (j + 1) + a).factorial : ℝ) * ‖z‖ ^ (d + 1 + a) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hj
            rw [Nat.choose_succ_succ, Nat.cast_add,
              show d - (j + 1) + (a + 1) = d - j + a by omega,
              show d + 1 - (j + 1) + a = d - j + a by omega]
            ring
          linear_combination hmid

/-- Factorial cancellation: `(h + d).choose d * d.choose j * (d - j)! ≤ (h + d)^d / j!`. -/
lemma choose_mul_choose_mul_fact_le (h d j : Nat) (hj : j ≤ d) :
    ((h + d).choose d : ℝ) * (d.choose j : ℝ) * ((d - j).factorial : ℝ) * (j.factorial : ℝ) ≤
      ((h + d : Nat) : ℝ) ^ d := by
  have h1 : (h + d).choose d * d.factorial ≤ (h + d) ^ d := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow (h + d) d
  have h2 : d.choose j * (d - j).factorial * j.factorial = d.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial hj
    linarith [mul_comm (j.factorial) ((d - j).factorial)]
  have h3 : (h + d).choose d * d.choose j * (d - j).factorial * j.factorial ≤ (h + d) ^ d := by
    calc (h + d).choose d * d.choose j * (d - j).factorial * j.factorial
        = (h + d).choose d * (d.choose j * (d - j).factorial * j.factorial) := by ring
      _ = (h + d).choose d * d.factorial := by rw [h2]
      _ ≤ (h + d) ^ d := h1
  exact_mod_cast h3

/-- Exponential series partial sum bound `∑_{j ≤ d} x^j / j! ≤ exp x` for `x ≥ 0`. -/
lemma sum_div_factorial_le_exp (d : Nat) {x : ℝ} (hx : 0 ≤ x) :
    ∑ j ∈ range (d + 1), x ^ j / (j.factorial : ℝ) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx (d + 1)

lemma exp_six_lt_500 : Real.exp 6 < 500 := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h6]
  have h0 : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
  calc (Real.exp 1) ^ 6 ≤ (2.72 : ℝ) ^ 6 := pow_le_pow_left₀ h0 (le_of_lt h1) 6
    _ < 500 := by norm_num

/-- Uniform bound on a single correction arm `a < H` for `0 < z.re` and `‖z‖ ≤ 1 / (1000 * H)`:
`‖corrArm H a z‖ ≤ 2 * (500 * H * ‖z‖) ^ (a / 2)`. -/
lemma norm_corrArm_le (H a : Nat) (ha : a < H) {z : ℂ} (hzre : 0 < z.re)
    (hz : ‖z‖ ≤ 1 / (1000 * (H : ℝ))) :
    ‖corrArm H a z‖ ≤ 2 * (500 * (H : ℝ) * ‖z‖) ^ (a / 2) := by
  set d := a / 2
  set l := H - 1 - a
  set Q := Complex.exp (-2 * z)
  set q := Complex.exp (-z)
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hHz : (H : ℝ) * ‖z‖ ≤ 1 / 1000 := by
    have := mul_le_mul_of_nonneg_left hz (le_of_lt hHpos)
    have heq : (H : ℝ) * (1 / (1000 * (H : ℝ))) = 1 / 1000 := by field_simp
    linarith
  have hQle : ‖Q‖ ≤ 1 := by
    have hQeq : Q = Complex.exp (-(2 * z)) := by unfold Q; congr 1; ring
    rw [hQeq]
    exact le_of_lt (norm_exp_neg_lt_one (by show 0 < (2 * z).re; rw [Complex.mul_re]; simp; linarith))
  have hqle : ‖q‖ ≤ 1 := le_of_lt (norm_exp_neg_lt_one hzre)
  have hbox := norm_boxPoly_le l d hQle
  have hld : l + d ≤ H := by omega
  have hdz : 2 * (d : ℝ) * ‖z‖ ≤ 1 := by
    have hdH : (d : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show d ≤ H by omega)
    nlinarith [norm_nonneg z]
  have hs_bound : ‖((l + 1 : Nat) : ℂ) * z‖ + (d : ℝ) * ‖z‖ ≤ 1 / 4 := by
    rw [norm_mul, Complex.norm_natCast]
    have hl1d : ((l + 1 : Nat) : ℝ) + (d : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast (show l + 1 + d ≤ H by omega)
    nlinarith [norm_nonneg z]
  -- Part 1: ‖boxPoly l d Q‖ * ‖corrOp d z fC ((l+1)*z)‖ ≤ (500 * H * ‖z‖)^d
  have hpart1 : ‖boxPoly l d Q‖ * ‖corrOp d z fC (((l + 1 : Nat) : ℂ) * z)‖ ≤
      (500 * (H : ℝ) * ‖z‖) ^ d := by
    have hcop := norm_corrOp_fC_le d hdz d le_rfl (((l + 1 : Nat) : ℂ) * z) hs_bound
    have hmul : ‖boxPoly l d Q‖ * ‖corrOp d z fC (((l + 1 : Nat) : ℂ) * z)‖ ≤
        ((l + d).choose d : ℝ) *
          ∑ j ∈ range (d + 1), (d.choose j : ℝ) * (6 * (d : ℝ)) ^ j * ((d - j).factorial : ℝ) * ‖z‖ ^ d :=
      mul_le_mul hbox hcop (norm_nonneg _) (by positivity)
    rw [Finset.mul_sum] at hmul
    have hsum_le :
        (∑ j ∈ range (d + 1), ((l + d).choose d : ℝ) *
          ((d.choose j : ℝ) * (6 * (d : ℝ)) ^ j * ((d - j).factorial : ℝ) * ‖z‖ ^ d)) ≤
        ((H : ℝ) * ‖z‖) ^ d * Real.exp (6 * (d : ℝ)) := by
      have hterm : ∀ j ∈ range (d + 1),
          ((l + d).choose d : ℝ) * ((d.choose j : ℝ) * (6 * (d : ℝ)) ^ j * ((d - j).factorial : ℝ) * ‖z‖ ^ d) ≤
          ((H : ℝ) * ‖z‖) ^ d * ((6 * (d : ℝ)) ^ j / (j.factorial : ℝ)) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hch := choose_mul_choose_mul_fact_le l d j (by omega)
        have hldH : ((l + d : Nat) : ℝ) ^ d ≤ (H : ℝ) ^ d := by
          apply pow_le_pow_left₀ (by positivity) (by exact_mod_cast hld)
        have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
        have hdiv : ((l + d).choose d : ℝ) * (d.choose j : ℝ) * ((d - j).factorial : ℝ) ≤
            (H : ℝ) ^ d / (j.factorial : ℝ) := by
          rw [le_div_iff₀ hfac_pos]
          exact le_trans hch hldH
        have hnonneg : 0 ≤ (6 * (d : ℝ)) ^ j * ‖z‖ ^ d := by positivity
        calc ((l + d).choose d : ℝ) * ((d.choose j : ℝ) * (6 * (d : ℝ)) ^ j * ((d - j).factorial : ℝ) * ‖z‖ ^ d)
            = (((l + d).choose d : ℝ) * (d.choose j : ℝ) * ((d - j).factorial : ℝ)) *
                ((6 * (d : ℝ)) ^ j * ‖z‖ ^ d) := by ring
          _ ≤ ((H : ℝ) ^ d / (j.factorial : ℝ)) * ((6 * (d : ℝ)) ^ j * ‖z‖ ^ d) :=
              mul_le_mul_of_nonneg_right hdiv hnonneg
          _ = ((H : ℝ) * ‖z‖) ^ d * ((6 * (d : ℝ)) ^ j / (j.factorial : ℝ)) := by
                rw [mul_pow (H : ℝ) ‖z‖ d]; ring
      calc ∑ j ∈ range (d + 1), ((l + d).choose d : ℝ) *
              ((d.choose j : ℝ) * (6 * (d : ℝ)) ^ j * ((d - j).factorial : ℝ) * ‖z‖ ^ d)
          ≤ ∑ j ∈ range (d + 1), ((H : ℝ) * ‖z‖) ^ d * ((6 * (d : ℝ)) ^ j / (j.factorial : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ((H : ℝ) * ‖z‖) ^ d * ∑ j ∈ range (d + 1), (6 * (d : ℝ)) ^ j / (j.factorial : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((H : ℝ) * ‖z‖) ^ d * Real.exp (6 * (d : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_div_factorial_le_exp d (by positivity)) (by positivity)
    have hexp_d : Real.exp (6 * (d : ℝ)) ≤ (500 : ℝ) ^ d := by
      have h1 : Real.exp (6 * (d : ℝ)) = (Real.exp 6) ^ d := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [h1]
      exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos 6)) (le_of_lt exp_six_lt_500) d
    calc ‖boxPoly l d Q‖ * ‖corrOp d z fC (((l + 1 : Nat) : ℂ) * z)‖
        ≤ ((H : ℝ) * ‖z‖) ^ d * Real.exp (6 * (d : ℝ)) := le_trans hmul hsum_le
      _ ≤ ((H : ℝ) * ‖z‖) ^ d * (500 : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left hexp_d (by positivity)
      _ = (500 * (H : ℝ) * ‖z‖) ^ d := by rw [← mul_pow]; ring_nf
  -- Part 2: odd subtraction term ‖boxPoly l d Q‖ * ‖q^(l+1) * ∏_{i < d} (1 - q Q^i)‖ ≤ (500 * H * ‖z‖)^d
  have hpart2 : ‖boxPoly l d Q‖ * ‖q ^ (l + 1) * ∏ i ∈ range d, (1 - q * Q ^ i)‖ ≤
      (500 * (H : ℝ) * ‖z‖) ^ d := by
    rw [norm_mul, norm_pow, norm_prod]
    have hqpow : ‖q‖ ^ (l + 1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hqle
    have hprod : ∏ i ∈ range d, ‖1 - q * Q ^ i‖ ≤ (6 : ℝ) ^ d * (d.factorial : ℝ) * ‖z‖ ^ d := by
      have hfac : ∀ i ∈ range d, ‖1 - q * Q ^ i‖ ≤ 6 * ((i + 1 : Nat) : ℝ) * ‖z‖ := by
        intro i hi
        rw [Finset.mem_range] at hi
        have heq : q * Q ^ i = Complex.exp (-((2 * i + 1 : Nat) : ℂ) * z) := by
          unfold q Q
          rw [← Complex.exp_nat_mul, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [heq, ← norm_neg, neg_sub]
        have harg : ‖-((2 * i + 1 : Nat) : ℂ) * z‖ ≤ 1 := by
          rw [norm_mul, norm_neg, Complex.norm_natCast]
          have h2i : ((2 * i + 1 : Nat) : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show 2 * i + 1 ≤ H by omega)
          nlinarith [norm_nonneg z]
        calc ‖Complex.exp (-((2 * i + 1 : Nat) : ℂ) * z) - 1‖
            ≤ 3 * ‖-((2 * i + 1 : Nat) : ℂ) * z‖ := norm_exp_sub_one_le harg
          _ = 3 * ((2 * i + 1 : Nat) : ℝ) * ‖z‖ := by rw [norm_mul, norm_neg, Complex.norm_natCast]; ring
          _ ≤ 6 * ((i + 1 : Nat) : ℝ) * ‖z‖ := by
              have : ((2 * i + 1 : Nat) : ℝ) ≤ 2 * ((i + 1 : Nat) : ℝ) := by push_cast; linarith
              nlinarith [norm_nonneg z]
      calc ∏ i ∈ range d, ‖1 - q * Q ^ i‖
          ≤ ∏ i ∈ range d, (6 * ((i + 1 : Nat) : ℝ) * ‖z‖) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hfac
        _ = (6 : ℝ) ^ d * (∏ i ∈ range d, ((i + 1 : Nat) : ℝ)) * ‖z‖ ^ d := by
            simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        _ = (6 : ℝ) ^ d * (d.factorial : ℝ) * ‖z‖ ^ d := by
            congr 2
            have hnat : ∏ i ∈ range d, (i + 1) = d.factorial := by
              induction d with
              | zero => simp
              | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; ring
            exact_mod_cast hnat
    have hch_fac : ((l + d).choose d : ℝ) * (d.factorial : ℝ) ≤ (H : ℝ) ^ d := by
      have h1 : (l + d).choose d * d.factorial ≤ (l + d) ^ d := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow (l + d) d
      have h2 : (l + d) ^ d ≤ H ^ d := Nat.pow_le_pow_left hld d
      exact_mod_cast le_trans h1 h2
    calc ‖boxPoly l d Q‖ * (‖q‖ ^ (l + 1) * ∏ i ∈ range d, ‖1 - q * Q ^ i‖)
        ≤ ((l + d).choose d : ℝ) * (1 * ((6 : ℝ) ^ d * (d.factorial : ℝ) * ‖z‖ ^ d)) := by
          apply mul_le_mul hbox (mul_le_mul hqpow hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ = (6 : ℝ) ^ d * (((l + d).choose d : ℝ) * (d.factorial : ℝ)) * ‖z‖ ^ d := by ring
      _ ≤ (6 : ℝ) ^ d * (H : ℝ) ^ d * ‖z‖ ^ d := by
          have : 0 ≤ (6 : ℝ) ^ d * ‖z‖ ^ d := by positivity
          nlinarith
      _ ≤ (500 : ℝ) ^ d * (H : ℝ) ^ d * ‖z‖ ^ d := by
          have h6 : (6 : ℝ) ^ d ≤ (500 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
          have : 0 ≤ (H : ℝ) ^ d * ‖z‖ ^ d := by positivity
          nlinarith
      _ = (500 * (H : ℝ) * ‖z‖) ^ d := by simp only [mul_pow]
  -- Combine Q^d (norm ≤ 1) and both parts
  unfold corrArm
  dsimp only
  have hQd : ‖Q ^ d‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg Q) hQle
  rw [norm_mul, norm_mul]
  have h1 : ‖Q ^ d‖ * ‖boxPoly l d Q‖ ≤ ‖boxPoly l d Q‖ := by nlinarith [norm_nonneg (boxPoly l d Q)]
  have hsub : ‖corrOp d z fC (((l + 1 : Nat) : ℂ) * z) -
      if a % 2 = 1 then q ^ (l + 1) * ∏ i ∈ range d, (1 - q * Q ^ i) else 0‖ ≤
      ‖corrOp d z fC (((l + 1 : Nat) : ℂ) * z)‖ + ‖q ^ (l + 1) * ∏ i ∈ range d, (1 - q * Q ^ i)‖ := by
    split_ifs
    · exact norm_sub_le _ _
    · rw [sub_zero]; linarith [norm_nonneg (q ^ (l + 1) * ∏ i ∈ range d, (1 - q * Q ^ i))]
  calc ‖Q ^ d‖ * ‖boxPoly l d Q‖ *
          ‖corrOp d z fC (((l + 1 : Nat) : ℂ) * z) -
            if a % 2 = 1 then q ^ (l + 1) * ∏ i ∈ range d, (1 - q * Q ^ i) else 0‖
      ≤ ‖boxPoly l d Q‖ *
          (‖corrOp d z fC (((l + 1 : Nat) : ℂ) * z)‖ + ‖q ^ (l + 1) * ∏ i ∈ range d, (1 - q * Q ^ i)‖) := by
        exact mul_le_mul h1 hsub (norm_nonneg _) (norm_nonneg _)
    _ = ‖boxPoly l d Q‖ * ‖corrOp d z fC (((l + 1 : Nat) : ℂ) * z)‖ +
        ‖boxPoly l d Q‖ * ‖q ^ (l + 1) * ∏ i ∈ range d, (1 - q * Q ^ i)‖ := mul_add _ _ _
    _ ≤ (500 * (H : ℝ) * ‖z‖) ^ d + (500 * (H : ℝ) * ‖z‖) ^ d := add_le_add hpart1 hpart2
    _ = 2 * (500 * (H : ℝ) * ‖z‖) ^ d := by ring

/-- For `0 < z.re` and `‖z‖ ≤ 1 / (1000 * H)`, the sum of the tail arms `6 ≤ a < H` (`d ≥ 3`) has norm
at most `10^9 * H^3 * ‖z‖^3`. -/
lemma norm_corrTail_le (H : Nat) {z : ℂ} (hzre : 0 < z.re)
    (hz : ‖z‖ ≤ 1 / (1000 * (H : ℝ))) :
    ‖∑ a ∈ Ico 6 H, corrArm H a z‖ ≤ 1000000000 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by
  by_cases hH6 : H ≤ 6
  · have hemp : Ico 6 H = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  set r : ℝ := 500 * (H : ℝ) * ‖z‖
  have hr0 : 0 ≤ r := by positivity
  have hr_half : r ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hz (show (0 : ℝ) ≤ 500 * (H : ℝ) by positivity)
    have heq : 500 * (H : ℝ) * (1 / (1000 * (H : ℝ))) = 1 / 2 := by field_simp; ring
    linarith
  calc ‖∑ a ∈ Ico 6 H, corrArm H a z‖
      ≤ ∑ a ∈ Ico 6 H, ‖corrArm H a z‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ Ico 6 H, 2 * r ^ (a / 2) := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [Finset.mem_Ico] at ha
        exact norm_corrArm_le H a ha.2 hzre hz
    _ ≤ ∑ d ∈ Ico 3 (H / 2 + 1), 4 * r ^ d := by
        -- Group a = 2d and a = 2d + 1 together
        have hsub : Ico 6 H ⊆ (Ico 3 (H / 2 + 1)).biUnion (fun d => {2 * d, 2 * d + 1}) := by
          intro a ha
          rw [Finset.mem_Ico] at ha
          rw [Finset.mem_biUnion]
          refine ⟨a / 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        calc ∑ a ∈ Ico 6 H, 2 * r ^ (a / 2)
            ≤ ∑ a ∈ (Ico 3 (H / 2 + 1)).biUnion (fun d => {2 * d, 2 * d + 1}), 2 * r ^ (a / 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = ∑ d ∈ Ico 3 (H / 2 + 1), ∑ a ∈ ({2 * d, 2 * d + 1} : Finset Nat), 2 * r ^ (a / 2) := by
              refine Finset.sum_biUnion fun d1 _ d2 _ hne => ?_
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
              omega
          _ = ∑ d ∈ Ico 3 (H / 2 + 1), 4 * r ^ d := by
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.sum_pair (by omega)]
              simp only [show 2 * d / 2 = d by omega, show (2 * d + 1) / 2 = d by omega]
              ring
    _ ≤ 8 * r ^ 3 := by
        have hgeom : ∀ N : Nat, ∑ d ∈ range N, r ^ (d + 3) ≤ 2 * r ^ 3 := by
          intro N
          have hpull : ∑ d ∈ range N, r ^ (d + 3) = r ^ 3 * ∑ d ∈ range N, r ^ d := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by rw [pow_add]; ring
          rw [hpull]
          have hsum_le2 : ∑ d ∈ range N, r ^ d ≤ 2 := by
            calc ∑ d ∈ range N, r ^ d ≤ ∑ d ∈ range N, ((1 / 2 : ℝ) ^ d) :=
                  Finset.sum_le_sum fun d _ => pow_le_pow_left₀ hr0 hr_half d
              _ ≤ 2 := by
                  have hgeo := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) N
                  rw [hgeo]
                  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
                  have hval : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
                  linarith
          nlinarith [pow_nonneg hr0 3]
        have hshift : ∑ d ∈ Ico 3 (H / 2 + 1), 4 * r ^ d =
            4 * ∑ j ∈ range (H / 2 + 1 - 3), r ^ (j + 3) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun d _ => d - 3) ?_ ?_ ?_ ?_
          · intro d hd; rw [Finset.mem_Ico] at hd; rw [Finset.mem_range]; omega
          · intro d1 hd1 d2 hd2 h; rw [Finset.mem_Ico] at hd1 hd2; omega
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨j + 3, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro d hd; rw [Finset.mem_Ico] at hd; rw [Nat.sub_add_cancel hd.1]
        rw [hshift]
        linarith [hgeom (H / 2 + 1 - 3)]
    _ = 1000000000 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by
        unfold r; ring

/-! ## Section 4: Explicit order-2 Taylor expansion of arms `a = 0..5` -/

lemma deriv_fC_eq {w : ℂ} (hw : |w.im| ≤ 3 / 2) :
    deriv fC w = -Complex.exp w / (Complex.exp w + 1) ^ 2 := by
  have hne := exp_add_one_ne_zero hw
  have h1 : HasDerivAt (fun u : ℂ => Complex.exp u + 1) (Complex.exp w) w := by
    simpa using (Complex.hasDerivAt_exp w).add_const (1 : ℂ)
  have h2 : HasDerivAt fC (-Complex.exp w / (Complex.exp w + 1) ^ 2) w :=
    hasDerivAt_of_eq (h1.inv hne) fun _ => rfl
  exact h2.deriv

lemma deriv2_fC_zero : deriv (deriv fC) 0 = 0 := by
  have hev : deriv fC =ᶠ[nhds (0 : ℂ)] fun u => -Complex.exp u / (Complex.exp u + 1) ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with u hu
    rw [mem_ball_zero_iff] at hu
    exact deriv_fC_eq (le_trans (Complex.abs_im_le_norm u) (by linarith))
  rw [hev.deriv_eq]
  have hne : (Complex.exp (0 : ℂ) + 1) ^ 2 ≠ 0 := by norm_num
  have hd_num : HasDerivAt (fun u : ℂ => -Complex.exp u) (-Complex.exp 0) 0 :=
    (Complex.hasDerivAt_exp 0).neg
  have hd_den : HasDerivAt (fun u : ℂ => (Complex.exp u + 1) ^ 2)
      (2 * (Complex.exp 0 + 1) ^ (2 - 1) * Complex.exp 0) 0 := by
    have h1 : HasDerivAt (fun u : ℂ => Complex.exp u + 1) (Complex.exp 0) 0 := by
      simpa using (Complex.hasDerivAt_exp 0).add_const (1 : ℂ)
    exact h1.pow 2
  have hq : HasDerivAt (fun u : ℂ => -Complex.exp u / (Complex.exp u + 1) ^ 2)
      ((-Complex.exp 0 * (Complex.exp 0 + 1) ^ 2 -
        -Complex.exp 0 * (2 * (Complex.exp 0 + 1) ^ (2 - 1) * Complex.exp 0)) /
        ((Complex.exp 0 + 1) ^ 2) ^ 2) 0 :=
    hasDerivAt_of_eq (hd_num.div hd_den hne) fun _ => rfl
  rw [hq.deriv]
  norm_num

lemma norm_deriv2_fC_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) : ‖deriv (deriv fC) w‖ ≤ 6 * ‖w‖ := by
  have h3 : ∀ u ∈ closedBall (0 : ℂ) (1 / 4), ‖deriv (deriv (deriv fC)) u‖ ≤ 6 := by
    intro u hu
    have hun : ‖u‖ ≤ 1 / 4 := by simpa [mem_closedBall, dist_zero_right] using hu
    have h := norm_iteratedDeriv_fC_le 3 hun
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, Nat.factorial] at h
    norm_num at h
    exact h
  have hdiff : ∀ u ∈ closedBall (0 : ℂ) (1 / 4), DifferentiableAt ℂ (deriv (deriv fC)) u := by
    intro u hu
    have hun : ‖u‖ ≤ 1 / 4 := by simpa [mem_closedBall, dist_zero_right] using hu
    have h := differentiableAt_iteratedDeriv_fC 2 hun
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h
  exact mvt_origin hw hdiff h3 deriv2_fC_zero

lemma norm_deriv_fC_add_quarter_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    ‖deriv fC w + 1 / 4‖ ≤ 6 * ‖w‖ ^ 2 := by
  have h0 : deriv fC 0 + 1 / 4 = 0 := by
    rw [deriv_fC_eq (by simp; norm_num)]; norm_num
  have h := mvt_origin (g := fun u => deriv fC u + 1 / 4) (r := ‖w‖) (C := 6 * ‖w‖) le_rfl
    (fun u hu => by
      have hun : ‖u‖ ≤ ‖w‖ := by simpa [mem_closedBall, dist_zero_right] using hu
      have hd := differentiableAt_iteratedDeriv_fC 1 (le_trans hun hw)
      simp only [iteratedDeriv_one] at hd
      exact hd.add (differentiableAt_const _))
    (fun u hu => by
      have hun : ‖u‖ ≤ ‖w‖ := by simpa [mem_closedBall, dist_zero_right] using hu
      have hd : deriv (fun v => deriv fC v + 1 / 4) u = deriv (deriv fC) u := by
        have h1 := differentiableAt_iteratedDeriv_fC 1 (le_trans hun hw)
        simp only [iteratedDeriv_one] at h1
        exact (h1.hasDerivAt.add_const (1 / 4 : ℂ)).deriv
      rw [hd]
      exact (norm_deriv2_fC_le (le_trans hun hw)).trans (by linarith))
    h0
  calc ‖deriv fC w + 1 / 4‖ ≤ 6 * ‖w‖ * ‖w‖ := h
    _ = 6 * ‖w‖ ^ 2 := by ring

lemma norm_fC_taylor {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    ‖fC w - (1 / 2 - w / 4)‖ ≤ 6 * ‖w‖ ^ 3 := by
  have h0 : fC 0 - (1 / 2 - (0 : ℂ) / 4) = 0 := by unfold fC; norm_num
  have h := mvt_origin (g := fun u => fC u - (1 / 2 - u / 4)) (r := ‖w‖) (C := 6 * ‖w‖ ^ 2) le_rfl
    (fun u hu => by
      have hun : ‖u‖ ≤ ‖w‖ := by simpa [mem_closedBall, dist_zero_right] using hu
      have hd := differentiableAt_fC (le_trans (Complex.abs_im_le_norm u) (by linarith))
      exact hd.sub ((differentiableAt_const _).sub (differentiableAt_id.div_const _)))
    (fun u hu => by
      have hun : ‖u‖ ≤ ‖w‖ := by simpa [mem_closedBall, dist_zero_right] using hu
      have hd1 := (differentiableAt_fC (le_trans (Complex.abs_im_le_norm u) (by linarith))).hasDerivAt
      have hd2 : HasDerivAt (fun v : ℂ => 1 / 2 - v / 4) (0 - 1 / 4) u :=
        hasDerivAt_of_eq ((hasDerivAt_const u (1 / 2 : ℂ)).sub ((hasDerivAt_id u).div_const (4 : ℂ)))
          fun _ => rfl
      have hd : deriv (fun v => fC v - (1 / 2 - v / 4)) u = deriv fC u + 1 / 4 := by
        have hsub : HasDerivAt (fun v => fC v - (1 / 2 - v / 4)) (deriv fC u - (0 - 1 / 4)) u :=
          hasDerivAt_of_eq (hd1.sub hd2) fun _ => rfl
        rw [hsub.deriv]; ring
      rw [hd]
      have hsq : ‖u‖ ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [norm_nonneg u, norm_nonneg w]
      exact (norm_deriv_fC_add_quarter_le (le_trans hun hw)).trans (by linarith))
    h0
  calc ‖fC w - (1 / 2 - w / 4)‖ ≤ 6 * ‖w‖ ^ 2 * ‖w‖ := h
    _ = 6 * ‖w‖ ^ 3 := by ring

lemma norm_fwdDiff1_fC_taylor {s z : ℂ} (hs : ‖s‖ + ‖z‖ ≤ 1 / 4) :
    ‖fwdDiff z fC s - z / 4‖ ≤ 6 * (‖s‖ + ‖z‖) ^ 2 * ‖z‖ := by
  set R := ‖s‖ + ‖z‖
  have hR : R ≤ 1 / 4 := hs
  have hs_mem : s ∈ closedBall (0 : ℂ) R := by
    simp only [mem_closedBall, dist_zero_right, R]; linarith [norm_nonneg z]
  have hsz_mem : s + z ∈ closedBall (0 : ℂ) R := by
    simp only [mem_closedBall, dist_zero_right, R]; exact norm_add_le s z
  have hdiff : ∀ u ∈ closedBall (0 : ℂ) R, DifferentiableAt ℂ (fun v => fC v + v / 4) u := by
    intro u hu
    have hun : ‖u‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hu
    exact (differentiableAt_fC (le_trans (Complex.abs_im_le_norm u) (by linarith))).add
      (differentiableAt_id.div_const _)
  have hbound : ∀ u ∈ closedBall (0 : ℂ) R, ‖deriv (fun v => fC v + v / 4) u‖ ≤ 6 * R ^ 2 := by
    intro u hu
    have hun : ‖u‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hu
    have hd1 := (differentiableAt_fC (le_trans (Complex.abs_im_le_norm u) (by linarith))).hasDerivAt
    have hd2 : HasDerivAt (fun v : ℂ => v / 4) (1 / 4) u := by
      simpa using (hasDerivAt_id u).div_const (4 : ℂ)
    have hadd : HasDerivAt (fun v => fC v + v / 4) (deriv fC u + 1 / 4) u :=
      hasDerivAt_of_eq (hd1.add hd2) fun _ => rfl
    rw [hadd.deriv]
    have hsq : ‖u‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg u]
    exact (norm_deriv_fC_add_quarter_le (le_trans hun hR)).trans (by linarith)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound
    (convex_closedBall (0 : ℂ) R) hsz_mem hs_mem
  have heq : (fC s + s / 4) - (fC (s + z) + (s + z) / 4) = fwdDiff z fC s - z / 4 := by
    unfold fwdDiff; ring
  have hdist : ‖s - (s + z)‖ = ‖z‖ := by rw [show s - (s + z) = -z by ring, norm_neg]
  rw [heq, hdist] at hmvt
  exact hmvt

lemma norm_fwdDiff2_fC_le {s z : ℂ} (hs : ‖s‖ + 2 * ‖z‖ ≤ 1 / 4) :
    ‖((fwdDiff z)^[2] fC) s‖ ≤ 6 * (‖s‖ + 2 * ‖z‖) * ‖z‖ ^ 2 := by
  set R := ‖s‖ + 2 * ‖z‖
  refine norm_fwdDiff_iter_le z 2 fC R (6 * R) ?_ ?_ s (by simp [R])
  · intro m _ w hw
    have hwn : ‖w‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hw
    exact differentiableAt_iteratedDeriv_fC m (le_trans hwn hs)
  · intro w hw
    have hwn : ‖w‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hw
    have h := norm_deriv2_fC_le (le_trans hwn hs)
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    linarith

lemma boxPoly_one_right (l : Nat) (Q : ℂ) :
    boxPoly l 1 Q = ∑ j ∈ range (l + 1), Q ^ j := by
  induction l with
  | zero => simp [boxPoly_zero_left]
  | succ l ih =>
    rw [boxPoly_pascal2 l 0 Q, boxPoly_zero_right, mul_one, ih]
    conv_rhs => rw [Finset.sum_range_succ]

lemma norm_Q_boxPoly_1_taylor (l : Nat) {z : ℂ} (hz : 2 * ((l + 1 : Nat) : ℝ) * ‖z‖ ≤ 1) :
    ‖Complex.exp (-2 * z) * boxPoly l 1 (Complex.exp (-2 * z)) -
      (((l + 1 : Nat) : ℂ) - ((l + 1 : Nat) : ℂ) * ((l + 2 : Nat) : ℂ) * z)‖ ≤
      12 * ((l + 1 : Nat) : ℝ) ^ 3 * ‖z‖ ^ 2 := by
  rw [boxPoly_one_right, Finset.mul_sum]
  have hsum_lin :
      (((l + 1 : Nat) : ℂ) - ((l + 1 : Nat) : ℂ) * ((l + 2 : Nat) : ℂ) * z) =
        ∑ j ∈ range (l + 1), ((1 : ℂ) - 2 * ((j + 1 : Nat) : ℂ) * z) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    congr 1
    have htri : ∀ m : Nat, ∑ j ∈ range (m + 1), (2 * (j + 1)) = (m + 1) * (m + 2) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    have htriC : (∑ j ∈ range (l + 1), (2 * ((j + 1 : Nat) : ℂ))) =
        ((l + 1 : Nat) : ℂ) * ((l + 2 : Nat) : ℂ) := by
      exact_mod_cast htri l
    rw [← Finset.sum_mul, htriC]
  rw [hsum_lin, ← Finset.sum_sub_distrib]
  calc ‖∑ j ∈ range (l + 1), (Complex.exp (-2 * z) * Complex.exp (-2 * z) ^ j -
          (1 - 2 * ((j + 1 : Nat) : ℂ) * z))‖
      ≤ ∑ j ∈ range (l + 1), ‖Complex.exp (-2 * z) * Complex.exp (-2 * z) ^ j -
          (1 - 2 * ((j + 1 : Nat) : ℂ) * z)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range (l + 1), 12 * ((l + 1 : Nat) : ℝ) ^ 2 * ‖z‖ ^ 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hexp : Complex.exp (-2 * z) * Complex.exp (-2 * z) ^ j =
            Complex.exp (-2 * ((j + 1 : Nat) : ℂ) * z) := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]
        have harg : ‖-2 * ((j + 1 : Nat) : ℂ) * z‖ ≤ 1 := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_natCast]
          have hj1 : ((j + 1 : Nat) : ℝ) ≤ ((l + 1 : Nat) : ℝ) := by exact_mod_cast (show j + 1 ≤ l + 1 by omega)
          nlinarith [norm_nonneg z]
        have hb := norm_exp_sub_linear_le harg
        have hrew : Complex.exp (-2 * ((j + 1 : Nat) : ℂ) * z) - 1 - (-2 * ((j + 1 : Nat) : ℂ) * z) =
            Complex.exp (-2 * ((j + 1 : Nat) : ℂ) * z) - (1 - 2 * ((j + 1 : Nat) : ℂ) * z) := by ring
        rw [hrew] at hb
        have hnorm : ‖-2 * ((j + 1 : Nat) : ℂ) * z‖ ≤ 2 * ((l + 1 : Nat) : ℝ) * ‖z‖ := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_natCast]
          have hj1 : ((j + 1 : Nat) : ℝ) ≤ ((l + 1 : Nat) : ℝ) := by exact_mod_cast (show j + 1 ≤ l + 1 by omega)
          nlinarith [norm_nonneg z]
        have hsq : ‖-2 * ((j + 1 : Nat) : ℂ) * z‖ ^ 2 ≤ 4 * ((l + 1 : Nat) : ℝ) ^ 2 * ‖z‖ ^ 2 := by
          have : (2 * ((l + 1 : Nat) : ℝ) * ‖z‖) ^ 2 = 4 * ((l + 1 : Nat) : ℝ) ^ 2 * ‖z‖ ^ 2 := by ring
          nlinarith [norm_nonneg (-2 * ((j + 1 : Nat) : ℂ) * z)]
        linarith
    _ = 12 * ((l + 1 : Nat) : ℝ) ^ 3 * ‖z‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

lemma norm_Q2_boxPoly_2_taylor (l : Nat) {z : ℂ} (hz : 4 * ((l + 1 : Nat) : ℝ) * ‖z‖ ≤ 1) :
    ‖Complex.exp (-2 * z) ^ 2 * boxPoly l 2 (Complex.exp (-2 * z)) -
      (((l + 2).choose 2 : Nat) : ℂ)‖ ≤
      12 * ((l + 2 : Nat) : ℝ) ^ 3 * ‖z‖ := by
  have h1 := boxPoly_one l 2
  unfold boxPoly at h1 ⊢
  rw [← h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc ‖∑ n ∈ range (l * 2 + 1), (Complex.exp (-2 * z) ^ 2 * ((Spec.boxCount l 2 n : ℂ) * Complex.exp (-2 * z) ^ n) -
          (Spec.boxCount l 2 n : ℂ) * (1 : ℂ) ^ n)‖
      ≤ ∑ n ∈ range (l * 2 + 1), ‖(Spec.boxCount l 2 n : ℂ) *
          (Complex.exp (-2 * ((n + 2 : Nat) : ℂ) * z) - 1)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => le_of_eq ?_)
        congr 1
        have hexp : Complex.exp (-2 * z) ^ 2 * Complex.exp (-2 * z) ^ n =
            Complex.exp (-2 * ((n + 2 : Nat) : ℂ) * z) := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [one_pow, mul_one, mul_left_comm, hexp]; ring
    _ ≤ ∑ n ∈ range (l * 2 + 1), ((Spec.boxCount l 2 n : Int) : ℝ) * (12 * ((l + 2 : Nat) : ℝ) * ‖z‖) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [Finset.mem_range] at hn
        rw [norm_mul, Complex.norm_intCast]
        have hnn : (0 : ℝ) ≤ (Spec.boxCount l 2 n : ℝ) := by exact_mod_cast boxCount_nonneg l 2 n
        rw [abs_of_nonneg hnn]
        apply mul_le_mul_of_nonneg_left _ hnn
        have harg : ‖-2 * ((n + 2 : Nat) : ℂ) * z‖ ≤ 1 := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_natCast]
          have hn2 : ((n + 2 : Nat) : ℝ) ≤ 2 * ((l + 1 : Nat) : ℝ) := by
            exact_mod_cast (show n + 2 ≤ 2 * (l + 1) by omega)
          nlinarith [norm_nonneg z]
        calc ‖Complex.exp (-2 * ((n + 2 : Nat) : ℂ) * z) - 1‖
            ≤ 3 * ‖-2 * ((n + 2 : Nat) : ℂ) * z‖ := norm_exp_sub_one_le harg
          _ = 6 * ((n + 2 : Nat) : ℝ) * ‖z‖ := by
              rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_natCast]; ring
          _ ≤ 12 * ((l + 2 : Nat) : ℝ) * ‖z‖ := by
              have hn2 : ((n + 2 : Nat) : ℝ) ≤ 2 * ((l + 2 : Nat) : ℝ) := by
                exact_mod_cast (show n + 2 ≤ 2 * (l + 2) by omega)
              nlinarith [norm_nonneg z]
    _ = (((l + 2).choose 2 : Nat) : ℝ) * (12 * ((l + 2 : Nat) : ℝ) * ‖z‖) := by
        rw [← Finset.sum_mul]
        congr 1
        have hre := congrArg Complex.re h1
        simp only [one_pow, mul_one, Complex.re_sum, Complex.intCast_re, Complex.natCast_re] at hre
        exact hre
    _ ≤ 12 * ((l + 2 : Nat) : ℝ) ^ 3 * ‖z‖ := by
        have hch : (((l + 2).choose 2 : Nat) : ℝ) ≤ ((l + 2 : Nat) : ℝ) ^ 2 := by
          have : (l + 2).choose 2 ≤ (l + 2) ^ 2 := by
            rw [Nat.choose_two_right]
            calc (l + 2) * (l + 2 - 1) / 2
                ≤ (l + 2) * (l + 2 - 1) := Nat.div_le_self _ _
              _ ≤ (l + 2) * (l + 2) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
              _ = (l + 2) ^ 2 := (sq _).symm
          exact_mod_cast this
        calc (((l + 2).choose 2 : Nat) : ℝ) * (12 * ((l + 2 : Nat) : ℝ) * ‖z‖)
            ≤ ((l + 2 : Nat) : ℝ) ^ 2 * (12 * ((l + 2 : Nat) : ℝ) * ‖z‖) :=
              mul_le_mul_of_nonneg_right hch (by positivity)
          _ = 12 * ((l + 2 : Nat) : ℝ) ^ 3 * ‖z‖ := by ring

private lemma norm_corrArm0_taylor (H : Nat) (hH6 : 6 ≤ H) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (1000 * (H : ℝ))) :
    ‖corrArm H 0 z - (1 / 2 - (H : ℂ) / 4 * z)‖ ≤ 6 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hHz : (H : ℝ) * ‖z‖ ≤ 1 / 1000 := by
    have := mul_le_mul_of_nonneg_left hz (le_of_lt hHpos)
    have heq : (H : ℝ) * (1 / (1000 * (H : ℝ))) = 1 / 1000 := by field_simp
    linarith
  have heq : corrArm H 0 z = fC ((H : ℂ) * z) := by
    unfold corrArm corrOp
    simp only [Nat.zero_div, pow_zero, one_mul, boxPoly_zero_right, Nat.sub_zero,
      Nat.zero_mod, zero_ne_one, ↓reduceIte, sub_zero]
    congr 1
    have : H - 1 + 1 = H := by omega
    rw [this]
  rw [heq]
  have harg : ‖(H : ℂ) * z‖ ≤ 1 / 4 := by
    rw [norm_mul, Complex.norm_natCast]; linarith
  have ht := norm_fC_taylor harg
  rw [norm_mul, Complex.norm_natCast, mul_pow] at ht
  have hmul : (H : ℂ) / 4 * z = (H : ℂ) * z / 4 := by ring
  rw [hmul]
  linarith

private lemma norm_corrArm1_taylor (H : Nat) (hH6 : 6 ≤ H) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (1000 * (H : ℝ))) :
    let H1 : ℂ := ((H - 1 : Nat) : ℂ)
    ‖corrArm H 1 z - (-1 / 2 + 3 * H1 / 4 * z - H1 ^ 2 / 2 * z ^ 2)‖ ≤
      9 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by
  intro H1
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hHz : (H : ℝ) * ‖z‖ ≤ 1 / 1000 := by
    have := mul_le_mul_of_nonneg_left hz (le_of_lt hHpos)
    have heq : (H : ℝ) * (1 / (1000 * (H : ℝ))) = 1 / 1000 := by field_simp
    linarith
  have hH1_le : ((H - 1 : Nat) : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Nat.sub_le H 1)
  have heq : corrArm H 1 z = fC (H1 * z) - Complex.exp (-(H1 * z)) := by
    unfold corrArm corrOp H1
    simp only [show (1 : Nat) / 2 = 0 by omega, pow_zero, one_mul, boxPoly_zero_right,
      show (1 : Nat) % 2 = 1 by omega, ↓reduceIte, range_zero, prod_empty, mul_one]
    have hsub : H - 1 - 1 + 1 = H - 1 := by omega
    rw [hsub]
    congr 1
    rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [heq]
  have harg : ‖H1 * z‖ ≤ 1 / 4 := by
    unfold H1; rw [norm_mul, Complex.norm_natCast]; nlinarith [norm_nonneg z]
  have harg' : ‖-(H1 * z)‖ ≤ 1 := by rw [norm_neg]; linarith
  have hf := norm_fC_taylor harg
  have hexp := norm_exp_sub_quad_le harg'
  have hrew : fC (H1 * z) - Complex.exp (-(H1 * z)) - (-1 / 2 + 3 * H1 / 4 * z - H1 ^ 2 / 2 * z ^ 2) =
      (fC (H1 * z) - (1 / 2 - H1 * z / 4)) -
        (Complex.exp (-(H1 * z)) - 1 - (-(H1 * z)) - (-(H1 * z)) ^ 2 / 2) := by ring
  rw [hrew]
  have hnorm3 : ‖H1 * z‖ ^ 3 ≤ (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by
    unfold H1; rw [norm_mul, Complex.norm_natCast, mul_pow]
    have : ((H - 1 : Nat) : ℝ) ^ 3 ≤ (H : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hH1_le 3
    nlinarith [pow_nonneg (norm_nonneg z) 3]
  rw [norm_neg] at hexp
  calc ‖(fC (H1 * z) - (1 / 2 - H1 * z / 4)) -
          (Complex.exp (-(H1 * z)) - 1 - -(H1 * z) - (-(H1 * z)) ^ 2 / 2)‖
      ≤ ‖fC (H1 * z) - (1 / 2 - H1 * z / 4)‖ +
          ‖Complex.exp (-(H1 * z)) - 1 - -(H1 * z) - (-(H1 * z)) ^ 2 / 2‖ := norm_sub_le _ _
    _ ≤ 6 * ‖H1 * z‖ ^ 3 + 3 * ‖H1 * z‖ ^ 3 := add_le_add hf hexp
    _ ≤ 9 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by linarith

private lemma norm_corrArm2_taylor (H : Nat) (hH6 : 6 ≤ H) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (1000 * (H : ℝ))) :
    let H2 : ℂ := ((H - 2 : Nat) : ℂ)
    ‖corrArm H 2 z - (H2 / 4 * z - H2 * (H2 + 1) / 4 * z ^ 2)‖ ≤
      100 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by
  intro H2
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hHz : (H : ℝ) * ‖z‖ ≤ 1 / 1000 := by
    have := mul_le_mul_of_nonneg_left hz (le_of_lt hHpos)
    have heq : (H : ℝ) * (1 / (1000 * (H : ℝ))) = 1 / 1000 := by field_simp
    linarith
  have heq : corrArm H 2 z =
      (Complex.exp (-2 * z) * boxPoly (H - 3) 1 (Complex.exp (-2 * z))) * fwdDiff z fC (H2 * z) := by
    unfold corrArm fwdDiff H2
    simp only [show (2 : Nat) / 2 = 1 by omega, pow_one, show (2 : Nat) % 2 = 0 by omega,
      zero_ne_one, ↓reduceIte, sub_zero, corrOp, Nat.cast_zero, mul_zero, zero_mul,
      Complex.exp_zero, one_mul]
    have h1 : H - 1 - 2 = H - 3 := by omega
    have h2 : H - 3 + 1 = H - 2 := by omega
    rw [h1, h2]
  rw [heq]
  set X := Complex.exp (-2 * z) * boxPoly (H - 3) 1 (Complex.exp (-2 * z))
  set A := H2 - H2 * (H2 + 1) * z
  set Y := fwdDiff z fC (H2 * z)
  set B := z / 4
  have hX : ‖X - A‖ ≤ 12 * (H : ℝ) ^ 3 * ‖z‖ ^ 2 := by
    have ht := norm_Q_boxPoly_1_taylor (H - 3) (z := z) (by
      have hle : ((H - 3 + 1 : Nat) : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show H - 3 + 1 ≤ H by omega)
      nlinarith [norm_nonneg z])
    have h1 : ((H - 3 + 1 : Nat) : ℂ) = H2 := by unfold H2; congr 1; omega
    have h2 : ((H - 3 + 2 : Nat) : ℂ) = H2 + 1 := by
      unfold H2; rw [show H - 3 + 2 = (H - 2) + 1 by omega]; push_cast; ring
    rw [h1, h2] at ht
    have hle : ((H - 3 + 1 : Nat) : ℝ) ^ 3 ≤ (H : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show H - 3 + 1 ≤ H by omega)) 3
    exact ht.trans (by nlinarith [pow_nonneg (norm_nonneg z) 2])
  have hY : ‖Y - B‖ ≤ 6 * (H : ℝ) ^ 2 * ‖z‖ ^ 3 := by
    have hs : ‖H2 * z‖ + ‖z‖ ≤ (H : ℝ) * ‖z‖ := by
      unfold H2; rw [norm_mul, Complex.norm_natCast]
      have : ((H - 2 : Nat) : ℝ) + 1 ≤ (H : ℝ) := by exact_mod_cast (show H - 2 + 1 ≤ H by omega)
      nlinarith [norm_nonneg z]
    have ht := norm_fwdDiff1_fC_taylor (s := H2 * z) (z := z) (by linarith)
    have hsq : (‖H2 * z‖ + ‖z‖) ^ 2 ≤ ((H : ℝ) * ‖z‖) ^ 2 := by
      nlinarith [norm_nonneg (H2 * z), norm_nonneg z]
    calc ‖Y - B‖ ≤ 6 * (‖H2 * z‖ + ‖z‖) ^ 2 * ‖z‖ := ht
      _ ≤ 6 * ((H : ℝ) * ‖z‖) ^ 2 * ‖z‖ := by nlinarith [norm_nonneg z]
      _ = 6 * (H : ℝ) ^ 2 * ‖z‖ ^ 3 := by ring
  have hA : ‖A‖ ≤ 2 * (H : ℝ) := by
    have hH2n : ‖H2‖ ≤ (H : ℝ) := by unfold H2; rw [Complex.norm_natCast]; exact_mod_cast (Nat.sub_le H 2)
    have hH21n : ‖H2 + 1‖ ≤ (H : ℝ) := by
      have : H2 + 1 = ((H - 1 : Nat) : ℂ) := by unfold H2; rw [← Nat.cast_one, ← Nat.cast_add]; congr 1; omega
      rw [this, Complex.norm_natCast]; exact_mod_cast (Nat.sub_le H 1)
    calc ‖H2 - H2 * (H2 + 1) * z‖ ≤ ‖H2‖ + ‖H2 * (H2 + 1) * z‖ := norm_sub_le _ _
      _ = ‖H2‖ + ‖H2‖ * ‖H2 + 1‖ * ‖z‖ := by rw [norm_mul, norm_mul]
      _ ≤ (H : ℝ) + (H : ℝ) * ((H : ℝ) * ‖z‖) := by
          have : ‖H2‖ * ‖H2 + 1‖ ≤ (H : ℝ) * (H : ℝ) := mul_le_mul hH2n hH21n (norm_nonneg _) (le_of_lt hHpos)
          nlinarith [norm_nonneg z]
      _ ≤ 2 * (H : ℝ) := by nlinarith
  have hB : ‖B‖ = ‖z‖ / 4 := by unfold B; rw [norm_div, Complex.norm_ofNat]
  have hAB : A * B = H2 / 4 * z - H2 * (H2 + 1) / 4 * z ^ 2 := by unfold A B; ring
  rw [← hAB, show X * Y - A * B = A * (Y - B) + (X - A) * B + (X - A) * (Y - B) by ring]
  have h1 : ‖A * (Y - B)‖ ≤ 12 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by
    rw [norm_mul]
    calc ‖A‖ * ‖Y - B‖ ≤ (2 * (H : ℝ)) * (6 * (H : ℝ) ^ 2 * ‖z‖ ^ 3) :=
          mul_le_mul hA hY (norm_nonneg _) (by positivity)
      _ = 12 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by ring
  have h2 : ‖(X - A) * B‖ ≤ 3 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by
    rw [norm_mul, hB]
    nlinarith [norm_nonneg z]
  have h3 : ‖(X - A) * (Y - B)‖ ≤ 72 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by
    rw [norm_mul]
    have hHz0 : 0 ≤ (H : ℝ) * ‖z‖ := mul_nonneg (le_of_lt hHpos) (norm_nonneg z)
    have hHz2 : ((H : ℝ) * ‖z‖) ^ 2 ≤ 1 := by nlinarith only [hHz, hHz0]
    calc ‖X - A‖ * ‖Y - B‖ ≤ (12 * (H : ℝ) ^ 3 * ‖z‖ ^ 2) * (6 * (H : ℝ) ^ 2 * ‖z‖ ^ 3) :=
          mul_le_mul hX hY (norm_nonneg _) (by positivity)
      _ = 72 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 * ((H : ℝ) * ‖z‖) ^ 2 := by ring
      _ ≤ 72 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left hHz2 (by positivity)
      _ = 72 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := mul_one _
  have ht1 := norm_add_le (A * (Y - B) + (X - A) * B) ((X - A) * (Y - B))
  have ht2 := norm_add_le (A * (Y - B)) ((X - A) * B)
  linarith [show (0 : ℝ) ≤ (H : ℝ) ^ 3 * ‖z‖ ^ 3 by positivity]

private lemma norm_corrArm3_taylor (H : Nat) (hH6 : 6 ≤ H) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (1000 * (H : ℝ))) :
    let H3 : ℂ := ((H - 3 : Nat) : ℂ)
    ‖corrArm H 3 z - (-(3 / 4) * H3 * z + (H3 * (H3 + 1 / 2) + 3 / 4 * H3 * (H3 + 1)) * z ^ 2)‖ ≤
      400 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by
  intro H3
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hHz : (H : ℝ) * ‖z‖ ≤ 1 / 1000 := by
    have := mul_le_mul_of_nonneg_left hz (le_of_lt hHpos)
    have heq : (H : ℝ) * (1 / (1000 * (H : ℝ))) = 1 / 1000 := by field_simp
    linarith
  have hz1 : ‖z‖ ≤ 1 / 1000 := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
    nlinarith [norm_nonneg z]
  have heq : corrArm H 3 z =
      (Complex.exp (-2 * z) * boxPoly (H - 4) 1 (Complex.exp (-2 * z))) *
        (fwdDiff z fC (H3 * z) - Complex.exp (-(H3 * z)) * (1 - Complex.exp (-z))) := by
    unfold corrArm fwdDiff H3
    simp only [show (3 : Nat) / 2 = 1 by omega, pow_one, show (3 : Nat) % 2 = 1 by omega,
      ↓reduceIte, range_one, prod_singleton, pow_zero, mul_one, corrOp, Nat.cast_zero,
      mul_zero, zero_mul, Complex.exp_zero, one_mul]
    have h1 : H - 1 - 3 = H - 4 := by omega
    have h2 : H - 4 + 1 = H - 3 := by omega
    rw [h1, h2]
    congr 2
    have hexp : Complex.exp (-z) ^ (H - 3) = Complex.exp (-(((H - 3 : Nat) : ℂ) * z)) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [hexp]
  rw [heq]
  set X := Complex.exp (-2 * z) * boxPoly (H - 4) 1 (Complex.exp (-2 * z))
  set A := H3 - H3 * (H3 + 1) * z
  set Y := fwdDiff z fC (H3 * z) - Complex.exp (-(H3 * z)) * (1 - Complex.exp (-z))
  set B := -(3 / 4) * z + (H3 + 1 / 2) * z ^ 2
  have hX : ‖X - A‖ ≤ 12 * (H : ℝ) ^ 3 * ‖z‖ ^ 2 := by
    have ht := norm_Q_boxPoly_1_taylor (H - 4) (z := z) (by
      have hle : ((H - 4 + 1 : Nat) : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show H - 4 + 1 ≤ H by omega)
      nlinarith [norm_nonneg z])
    have h1 : ((H - 4 + 1 : Nat) : ℂ) = H3 := by unfold H3; congr 1; omega
    have h2 : ((H - 4 + 2 : Nat) : ℂ) = H3 + 1 := by
      unfold H3; rw [show H - 4 + 2 = (H - 3) + 1 by omega]; push_cast; ring
    rw [h1, h2] at ht
    have hle : ((H - 4 + 1 : Nat) : ℝ) ^ 3 ≤ (H : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show H - 4 + 1 ≤ H by omega)) 3
    exact ht.trans (by nlinarith [pow_nonneg (norm_nonneg z) 2])
  have hY : ‖Y - B‖ ≤ 30 * (H : ℝ) ^ 2 * ‖z‖ ^ 3 := by
    have hY1 : ‖fwdDiff z fC (H3 * z) - z / 4‖ ≤ 6 * (H : ℝ) ^ 2 * ‖z‖ ^ 3 := by
      have hs : ‖H3 * z‖ + ‖z‖ ≤ (H : ℝ) * ‖z‖ := by
        unfold H3; rw [norm_mul, Complex.norm_natCast]
        have : ((H - 3 : Nat) : ℝ) + 1 ≤ (H : ℝ) := by exact_mod_cast (show H - 3 + 1 ≤ H by omega)
        nlinarith [norm_nonneg z]
      have ht := norm_fwdDiff1_fC_taylor (s := H3 * z) (z := z) (by linarith)
      have hsq : (‖H3 * z‖ + ‖z‖) ^ 2 ≤ ((H : ℝ) * ‖z‖) ^ 2 := by
        nlinarith [norm_nonneg (H3 * z), norm_nonneg z]
      calc ‖fwdDiff z fC (H3 * z) - z / 4‖ ≤ 6 * (‖H3 * z‖ + ‖z‖) ^ 2 * ‖z‖ := ht
        _ ≤ 6 * ((H : ℝ) * ‖z‖) ^ 2 * ‖z‖ := by nlinarith [norm_nonneg z]
        _ = 6 * (H : ℝ) ^ 2 * ‖z‖ ^ 3 := by ring
    have hY2 : ‖Complex.exp (-(H3 * z)) * (1 - Complex.exp (-z)) - (z - (H3 + 1 / 2) * z ^ 2)‖ ≤
        24 * (H : ℝ) ^ 2 * ‖z‖ ^ 3 := by
      set P := Complex.exp (-(H3 * z))
      set PA := (1 : ℂ) - H3 * z
      set Qp := (1 : ℂ) - Complex.exp (-z)
      set QB := z - z ^ 2 / 2
      have hH3n : ‖H3‖ ≤ (H : ℝ) := by unfold H3; rw [Complex.norm_natCast]; exact_mod_cast (Nat.sub_le H 3)
      have hP : ‖P - PA‖ ≤ 3 * (H : ℝ) ^ 2 * ‖z‖ ^ 2 := by
        have harg : ‖-(H3 * z)‖ ≤ 1 := by rw [norm_neg, norm_mul]; nlinarith [norm_nonneg z]
        have hb := norm_exp_sub_linear_le harg
        have hrew : Complex.exp (-(H3 * z)) - 1 - -(H3 * z) = P - PA := by unfold P PA; ring
        rw [hrew, norm_neg, norm_mul, mul_pow] at hb
        have hsq : ‖H3‖ ^ 2 ≤ (H : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hH3n 2
        exact hb.trans (by nlinarith [pow_nonneg (norm_nonneg z) 2])
      have hQp : ‖Qp - QB‖ ≤ 3 * ‖z‖ ^ 3 := by
        have harg : ‖-z‖ ≤ 1 := by rw [norm_neg]; linarith
        have hb := norm_exp_sub_quad_le harg
        have hrew : Qp - QB = -(Complex.exp (-z) - 1 - (-z) - (-z) ^ 2 / 2) := by unfold Qp QB; ring
        rw [hrew, norm_neg]; rwa [norm_neg] at hb
      have hPA : ‖PA‖ ≤ 2 := by
        unfold PA
        calc ‖(1 : ℂ) - H3 * z‖ ≤ ‖(1 : ℂ)‖ + ‖H3 * z‖ := norm_sub_le _ _
          _ = 1 + ‖H3‖ * ‖z‖ := by rw [norm_one, norm_mul]
          _ ≤ 1 + (H : ℝ) * ‖z‖ := by nlinarith [norm_nonneg z]
          _ ≤ 2 := by linarith
      have hQB : ‖QB‖ ≤ 2 * ‖z‖ := by
        unfold QB
        calc ‖z - z ^ 2 / 2‖ ≤ ‖z‖ + ‖z ^ 2 / 2‖ := norm_sub_le _ _
          _ = ‖z‖ + ‖z‖ ^ 2 / 2 := by rw [norm_div, norm_pow, Complex.norm_ofNat]
          _ ≤ 2 * ‖z‖ := by nlinarith only [hz1, norm_nonneg z]
      have hPAB : PA * QB - (z - (H3 + 1 / 2) * z ^ 2) = H3 * z ^ 3 / 2 := by unfold PA QB; ring
      have hdec : P * Qp - (z - (H3 + 1 / 2) * z ^ 2) =
          PA * (Qp - QB) + (P - PA) * QB + (P - PA) * (Qp - QB) + H3 * z ^ 3 / 2 := by
        linear_combination hPAB
      rw [hdec]
      have hH1ge : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
      have hH2ge : (1 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith only [hH1ge]
      have h1 : ‖PA * (Qp - QB)‖ ≤ 6 * (H : ℝ) ^ 2 * ‖z‖ ^ 3 := by
        rw [norm_mul]
        have : ‖PA‖ * ‖Qp - QB‖ ≤ 6 * ‖z‖ ^ 3 := by nlinarith only [hPA, hQp, norm_nonneg (Qp - QB)]
        nlinarith only [this, hH2ge, pow_nonneg (norm_nonneg z) 3]
      have h2 : ‖(P - PA) * QB‖ ≤ 6 * (H : ℝ) ^ 2 * ‖z‖ ^ 3 := by
        rw [norm_mul]
        have : ‖P - PA‖ * ‖QB‖ ≤ (3 * (H : ℝ) ^ 2 * ‖z‖ ^ 2) * (2 * ‖z‖) :=
          mul_le_mul hP hQB (norm_nonneg _) (by positivity)
        linarith [show (3 * (H : ℝ) ^ 2 * ‖z‖ ^ 2) * (2 * ‖z‖) = 6 * (H : ℝ) ^ 2 * ‖z‖ ^ 3 by ring]
      have h3 : ‖(P - PA) * (Qp - QB)‖ ≤ 9 * (H : ℝ) ^ 2 * ‖z‖ ^ 3 := by
        rw [norm_mul]
        have : ‖P - PA‖ * ‖Qp - QB‖ ≤ (3 * (H : ℝ) ^ 2 * ‖z‖ ^ 2) * (3 * ‖z‖ ^ 3) :=
          mul_le_mul hP hQp (norm_nonneg _) (by positivity)
        have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith only [hz1, norm_nonneg z]
        calc ‖P - PA‖ * ‖Qp - QB‖ ≤ 9 * (H : ℝ) ^ 2 * ‖z‖ ^ 3 * ‖z‖ ^ 2 := by linarith
          _ ≤ 9 * (H : ℝ) ^ 2 * ‖z‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left hz2 (by positivity)
          _ = 9 * (H : ℝ) ^ 2 * ‖z‖ ^ 3 := mul_one _
      have h4 : ‖H3 * z ^ 3 / 2‖ ≤ (H : ℝ) ^ 2 * ‖z‖ ^ 3 := by
        rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
        have hHle2 : ‖H3‖ ≤ (H : ℝ) ^ 2 := by nlinarith only [hH3n, hH1ge]
        nlinarith only [hHle2, pow_nonneg (norm_nonneg z) 3]
      have ht1 := norm_add_le (PA * (Qp - QB) + (P - PA) * QB + (P - PA) * (Qp - QB)) (H3 * z ^ 3 / 2)
      have ht2 := norm_add_le (PA * (Qp - QB) + (P - PA) * QB) ((P - PA) * (Qp - QB))
      have ht3 := norm_add_le (PA * (Qp - QB)) ((P - PA) * QB)
      linarith only [ht1, ht2, ht3, h1, h2, h3, h4, show (0 : ℝ) ≤ (H : ℝ) ^ 2 * ‖z‖ ^ 3 by positivity]
    have hrew : Y - B = (fwdDiff z fC (H3 * z) - z / 4) -
        (Complex.exp (-(H3 * z)) * (1 - Complex.exp (-z)) - (z - (H3 + 1 / 2) * z ^ 2)) := by
      unfold Y B; ring
    rw [hrew]
    exact (norm_sub_le _ _).trans (by linarith only [hY1, hY2])
  have hA : ‖A‖ ≤ 2 * (H : ℝ) := by
    have hH3n : ‖H3‖ ≤ (H : ℝ) := by unfold H3; rw [Complex.norm_natCast]; exact_mod_cast (Nat.sub_le H 3)
    have hH31n : ‖H3 + 1‖ ≤ (H : ℝ) := by
      have : H3 + 1 = ((H - 2 : Nat) : ℂ) := by unfold H3; rw [← Nat.cast_one, ← Nat.cast_add]; congr 1; omega
      rw [this, Complex.norm_natCast]; exact_mod_cast (Nat.sub_le H 2)
    calc ‖H3 - H3 * (H3 + 1) * z‖ ≤ ‖H3‖ + ‖H3 * (H3 + 1) * z‖ := norm_sub_le _ _
      _ = ‖H3‖ + ‖H3‖ * ‖H3 + 1‖ * ‖z‖ := by rw [norm_mul, norm_mul]
      _ ≤ (H : ℝ) + (H : ℝ) * ((H : ℝ) * ‖z‖) := by
          have : ‖H3‖ * ‖H3 + 1‖ ≤ (H : ℝ) * (H : ℝ) := mul_le_mul hH3n hH31n (norm_nonneg _) (le_of_lt hHpos)
          nlinarith only [this, hH3n, norm_nonneg z]
      _ ≤ 2 * (H : ℝ) := by nlinarith only [hHz, hHpos]
  have hB : ‖B‖ ≤ 2 * ‖z‖ := by
    unfold B
    have hH31n : ‖H3 + 1 / 2‖ ≤ (H : ℝ) := by
      have hH3n : ‖H3‖ ≤ ((H - 3 : Nat) : ℝ) := by unfold H3; rw [Complex.norm_natCast]
      have : ((H - 3 : Nat) : ℝ) + 1 / 2 ≤ (H : ℝ) := by
        have h1 : ((H - 3 : Nat) : ℝ) + 3 = (H : ℝ) := by exact_mod_cast (Nat.sub_add_cancel (by omega : 3 ≤ H))
        linarith
      calc ‖H3 + 1 / 2‖ ≤ ‖H3‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
        _ ≤ ((H - 3 : Nat) : ℝ) + 1 / 2 := by simp [hH3n]
        _ ≤ (H : ℝ) := this
    calc ‖-(3 / 4 : ℂ) * z + (H3 + 1 / 2) * z ^ 2‖
        ≤ ‖-(3 / 4 : ℂ) * z‖ + ‖(H3 + 1 / 2) * z ^ 2‖ := norm_add_le _ _
      _ = (3 / 4 : ℝ) * ‖z‖ + ‖H3 + 1 / 2‖ * ‖z‖ ^ 2 := by
          rw [norm_mul, norm_neg, norm_div, Complex.norm_ofNat, Complex.norm_ofNat, norm_mul, norm_pow]
      _ ≤ (3 / 4 : ℝ) * ‖z‖ + ((H : ℝ) * ‖z‖) * ‖z‖ := by nlinarith only [hH31n, norm_nonneg z]
      _ ≤ 2 * ‖z‖ := by nlinarith only [hHz, norm_nonneg z]
  have hAB_extra : A * B - (-(3 / 4) * H3 * z + (H3 * (H3 + 1 / 2) + 3 / 4 * H3 * (H3 + 1)) * z ^ 2) =
      -(H3 * (H3 + 1) * (H3 + 1 / 2)) * z ^ 3 := by unfold A B; ring
  have hdec : X * Y - (-(3 / 4) * H3 * z + (H3 * (H3 + 1 / 2) + 3 / 4 * H3 * (H3 + 1)) * z ^ 2) =
      A * (Y - B) + (X - A) * B + (X - A) * (Y - B) - H3 * (H3 + 1) * (H3 + 1 / 2) * z ^ 3 := by
    linear_combination hAB_extra
  rw [hdec]
  have h1 : ‖A * (Y - B)‖ ≤ 60 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by
    rw [norm_mul]
    calc ‖A‖ * ‖Y - B‖ ≤ (2 * (H : ℝ)) * (30 * (H : ℝ) ^ 2 * ‖z‖ ^ 3) :=
          mul_le_mul hA hY (norm_nonneg _) (by positivity)
      _ = 60 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by ring
  have h2 : ‖(X - A) * B‖ ≤ 24 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by
    rw [norm_mul]
    calc ‖X - A‖ * ‖B‖ ≤ (12 * (H : ℝ) ^ 3 * ‖z‖ ^ 2) * (2 * ‖z‖) :=
          mul_le_mul hX hB (norm_nonneg _) (by positivity)
      _ = 24 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by ring
  have h3 : ‖(X - A) * (Y - B)‖ ≤ 300 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by
    rw [norm_mul]
    have hHz0 : 0 ≤ (H : ℝ) * ‖z‖ := mul_nonneg (le_of_lt hHpos) (norm_nonneg z)
    have hHz2 : ((H : ℝ) * ‖z‖) ^ 2 ≤ 1 / 2 := by nlinarith only [hHz, hHz0]
    calc ‖X - A‖ * ‖Y - B‖ ≤ (12 * (H : ℝ) ^ 3 * ‖z‖ ^ 2) * (30 * (H : ℝ) ^ 2 * ‖z‖ ^ 3) :=
          mul_le_mul hX hY (norm_nonneg _) (by positivity)
      _ = 360 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 * ((H : ℝ) * ‖z‖) ^ 2 := by ring
      _ ≤ 360 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 * (1 / 2) := mul_le_mul_of_nonneg_left hHz2 (by positivity)
      _ ≤ 300 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by nlinarith only [show (0 : ℝ) ≤ (H : ℝ) ^ 3 * ‖z‖ ^ 3 by positivity]
  have h4 : ‖H3 * (H3 + 1) * (H3 + 1 / 2) * z ^ 3‖ ≤ (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by
    have hH3n : ‖H3‖ ≤ (H : ℝ) := by unfold H3; rw [Complex.norm_natCast]; exact_mod_cast (Nat.sub_le H 3)
    have hH31n : ‖H3 + 1‖ ≤ (H : ℝ) := by
      have : H3 + 1 = ((H - 2 : Nat) : ℂ) := by unfold H3; rw [← Nat.cast_one, ← Nat.cast_add]; congr 1; omega
      rw [this, Complex.norm_natCast]; exact_mod_cast (Nat.sub_le H 2)
    have hH3h : ‖H3 + 1 / 2‖ ≤ (H : ℝ) := by
      have h3 : ((H - 3 : Nat) : ℝ) + 1 / 2 ≤ (H : ℝ) := by
        have : ((H - 3 : Nat) : ℝ) + 3 = (H : ℝ) := by exact_mod_cast (Nat.sub_add_cancel (by omega : 3 ≤ H))
        linarith
      calc ‖H3 + 1 / 2‖ ≤ ‖H3‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
        _ ≤ ((H - 3 : Nat) : ℝ) + 1 / 2 := by unfold H3; rw [Complex.norm_natCast]; simp
        _ ≤ (H : ℝ) := h3
    rw [norm_mul, norm_mul, norm_mul, norm_pow]
    have hprod : ‖H3‖ * ‖H3 + 1‖ * ‖H3 + 1 / 2‖ ≤ (H : ℝ) ^ 3 := by
      have hp1 : ‖H3‖ * ‖H3 + 1‖ ≤ (H : ℝ) * (H : ℝ) :=
        mul_le_mul hH3n hH31n (norm_nonneg _) (le_of_lt hHpos)
      calc ‖H3‖ * ‖H3 + 1‖ * ‖H3 + 1 / 2‖ ≤ ((H : ℝ) * (H : ℝ)) * (H : ℝ) :=
            mul_le_mul hp1 hH3h (norm_nonneg _) (by positivity)
        _ = (H : ℝ) ^ 3 := by ring
    exact mul_le_mul_of_nonneg_right hprod (pow_nonneg (norm_nonneg z) 3)
  have ht1 := norm_sub_le (A * (Y - B) + (X - A) * B + (X - A) * (Y - B)) (H3 * (H3 + 1) * (H3 + 1 / 2) * z ^ 3)
  have ht2 := norm_add_le (A * (Y - B) + (X - A) * B) ((X - A) * (Y - B))
  have ht3 := norm_add_le (A * (Y - B)) ((X - A) * B)
  linarith only [ht1, ht2, ht3, h1, h2, h3, h4, show (0 : ℝ) ≤ (H : ℝ) ^ 3 * ‖z‖ ^ 3 by positivity]

private lemma norm_corrOp2_taylor (H m : Nat) (hH6 : 6 ≤ H) (hm : m + 2 ≤ H) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (1000 * (H : ℝ))) :
    ‖corrOp 2 z fC ((m : ℂ) * z) - z ^ 2 / 2‖ ≤ 20 * (H : ℝ) * ‖z‖ ^ 3 := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hHz : (H : ℝ) * ‖z‖ ≤ 1 / 1000 := by
    have := mul_le_mul_of_nonneg_left hz (le_of_lt hHpos)
    have heq : (H : ℝ) * (1 / (1000 * (H : ℝ))) = 1 / 1000 := by field_simp
    linarith
  have hz1 : ‖z‖ ≤ 1 / 1000 := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
    nlinarith [norm_nonneg z]
  have hrew : corrOp 2 z fC ((m : ℂ) * z) =
      ((fwdDiff z)^[2] fC) ((m : ℂ) * z) + (1 - Complex.exp (-2 * z)) * fwdDiff z fC ((m : ℂ) * z + z) := by
    simp only [corrOp, Function.iterate_succ_apply', Function.iterate_zero_apply, fwdDiff,
      Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, mul_one, Complex.exp_zero, one_mul]
    ring
  rw [hrew]
  have hmR : (m : ℝ) + 2 ≤ (H : ℝ) := by exact_mod_cast hm
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
  have hs2 : ‖(m : ℂ) * z‖ + 2 * ‖z‖ ≤ (H : ℝ) * ‖z‖ := by
    rw [norm_mul, Complex.norm_natCast]; nlinarith [norm_nonneg z]
  have hfd2 : ‖((fwdDiff z)^[2] fC) ((m : ℂ) * z)‖ ≤ 6 * (H : ℝ) * ‖z‖ ^ 3 := by
    have ht := norm_fwdDiff2_fC_le (s := (m : ℂ) * z) (z := z) (by linarith)
    calc ‖((fwdDiff z)^[2] fC) ((m : ℂ) * z)‖ ≤ 6 * (‖(m : ℂ) * z‖ + 2 * ‖z‖) * ‖z‖ ^ 2 := ht
      _ ≤ 6 * ((H : ℝ) * ‖z‖) * ‖z‖ ^ 2 := by nlinarith [pow_nonneg (norm_nonneg z) 2]
      _ = 6 * (H : ℝ) * ‖z‖ ^ 3 := by ring
  set E2 := 1 - Complex.exp (-2 * z)
  set F1 := fwdDiff z fC ((m : ℂ) * z + z)
  have hE2 : ‖E2 - 2 * z‖ ≤ 12 * ‖z‖ ^ 2 := by
    have harg : ‖-2 * z‖ ≤ 1 := by rw [norm_mul, norm_neg, Complex.norm_ofNat]; linarith
    have hb := norm_exp_sub_linear_le harg
    have h1 : E2 - 2 * z = -(Complex.exp (-2 * z) - 1 - (-2 * z)) := by unfold E2; ring
    rw [h1, norm_neg]
    rw [norm_mul, norm_neg, Complex.norm_ofNat, mul_pow] at hb
    linarith [show 3 * (2 ^ 2 * ‖z‖ ^ 2) = 12 * ‖z‖ ^ 2 by ring]
  have hF1 : ‖F1 - z / 4‖ ≤ 6 * (H : ℝ) ^ 2 * ‖z‖ ^ 3 := by
    have hs1 : ‖(m : ℂ) * z + z‖ + ‖z‖ ≤ (H : ℝ) * ‖z‖ := by
      have : (m : ℂ) * z + z = ((m + 1 : Nat) : ℂ) * z := by push_cast; ring
      rw [this, norm_mul, Complex.norm_natCast]
      have : ((m + 1 : Nat) : ℝ) + 1 ≤ (H : ℝ) := by exact_mod_cast hm
      nlinarith [norm_nonneg z]
    have ht := norm_fwdDiff1_fC_taylor (s := (m : ℂ) * z + z) (z := z) (by linarith)
    have hsq : (‖(m : ℂ) * z + z‖ + ‖z‖) ^ 2 ≤ ((H : ℝ) * ‖z‖) ^ 2 := by
      nlinarith [norm_nonneg ((m : ℂ) * z + z), norm_nonneg z]
    calc ‖F1 - z / 4‖ ≤ 6 * (‖(m : ℂ) * z + z‖ + ‖z‖) ^ 2 * ‖z‖ := ht
      _ ≤ 6 * ((H : ℝ) * ‖z‖) ^ 2 * ‖z‖ := by nlinarith [norm_nonneg z]
      _ = 6 * (H : ℝ) ^ 2 * ‖z‖ ^ 3 := by ring
  have hprod : ‖E2 * F1 - z ^ 2 / 2‖ ≤ 14 * (H : ℝ) * ‖z‖ ^ 3 := by
    have hdec : E2 * F1 - z ^ 2 / 2 = (2 * z) * (F1 - z / 4) + (E2 - 2 * z) * (z / 4) +
        (E2 - 2 * z) * (F1 - z / 4) := by ring
    rw [hdec]
    have ha : ‖(2 * z) * (F1 - z / 4)‖ ≤ (H : ℝ) * ‖z‖ ^ 3 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      calc 2 * ‖z‖ * ‖F1 - z / 4‖ ≤ 2 * ‖z‖ * (6 * (H : ℝ) ^ 2 * ‖z‖ ^ 3) :=
            mul_le_mul_of_nonneg_left hF1 (by positivity)
        _ = 12 * ((H : ℝ) * ‖z‖) * ((H : ℝ) * ‖z‖ ^ 3) := by ring
        _ ≤ 12 * (1 / 1000) * ((H : ℝ) * ‖z‖ ^ 3) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (H : ℝ) * ‖z‖ ^ 3 := by nlinarith only [show (0 : ℝ) ≤ (H : ℝ) * ‖z‖ ^ 3 by positivity]
    have hb : ‖(E2 - 2 * z) * (z / 4)‖ ≤ 3 * (H : ℝ) * ‖z‖ ^ 3 := by
      rw [norm_mul, norm_div, Complex.norm_ofNat]
      have : ‖E2 - 2 * z‖ * (‖z‖ / 4) ≤ 3 * ‖z‖ ^ 3 := by nlinarith only [hE2, norm_nonneg z]
      nlinarith only [this, hH1, pow_nonneg (norm_nonneg z) 3]
    have hc : ‖(E2 - 2 * z) * (F1 - z / 4)‖ ≤ (H : ℝ) * ‖z‖ ^ 3 := by
      rw [norm_mul]
      calc ‖E2 - 2 * z‖ * ‖F1 - z / 4‖ ≤ (12 * ‖z‖ ^ 2) * (6 * (H : ℝ) ^ 2 * ‖z‖ ^ 3) :=
            mul_le_mul hE2 hF1 (norm_nonneg _) (by positivity)
        _ = 72 * ((H : ℝ) * ‖z‖) * ‖z‖ * ((H : ℝ) * ‖z‖ ^ 3) := by ring
        _ ≤ 72 * (1 / 1000) * (1 / 1000) * ((H : ℝ) * ‖z‖ ^ 3) := by
            have h1 : 72 * ((H : ℝ) * ‖z‖) * ‖z‖ ≤ 72 * (1 / 1000) * (1 / 1000) := by
              nlinarith only [hHz, hz1, norm_nonneg z, mul_nonneg (le_of_lt hHpos) (norm_nonneg z)]
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ (H : ℝ) * ‖z‖ ^ 3 := by nlinarith only [show (0 : ℝ) ≤ (H : ℝ) * ‖z‖ ^ 3 by positivity]
    have ht1 := norm_add_le ((2 * z) * (F1 - z / 4) + (E2 - 2 * z) * (z / 4)) ((E2 - 2 * z) * (F1 - z / 4))
    have ht2 := norm_add_le ((2 * z) * (F1 - z / 4)) ((E2 - 2 * z) * (z / 4))
    linarith only [ht1, ht2, ha, hb, hc, show (0 : ℝ) ≤ (H : ℝ) * ‖z‖ ^ 3 by positivity]
  have hrew2 : ((fwdDiff z)^[2] fC) ((m : ℂ) * z) + E2 * F1 - z ^ 2 / 2 =
      ((fwdDiff z)^[2] fC) ((m : ℂ) * z) + (E2 * F1 - z ^ 2 / 2) := by ring
  rw [hrew2]
  exact (norm_add_le _ _).trans (by linarith only [hfd2, hprod])

private lemma norm_corrArm4_taylor (H : Nat) (hH6 : 6 ≤ H) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (1000 * (H : ℝ))) :
    ‖corrArm H 4 z - ((((H - 3).choose 2 : Nat) : ℂ) * (z ^ 2 / 2))‖ ≤
      100 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hHz : (H : ℝ) * ‖z‖ ≤ 1 / 1000 := by
    have := mul_le_mul_of_nonneg_left hz (le_of_lt hHpos)
    have heq : (H : ℝ) * (1 / (1000 * (H : ℝ))) = 1 / 1000 := by field_simp
    linarith
  have heq : corrArm H 4 z =
      (Complex.exp (-2 * z) ^ 2 * boxPoly (H - 5) 2 (Complex.exp (-2 * z))) *
        corrOp 2 z fC (((H - 4 : Nat) : ℂ) * z) := by
    unfold corrArm
    simp only [show (4 : Nat) / 2 = 2 by omega, show (4 : Nat) % 2 = 0 by omega,
      zero_ne_one, ↓reduceIte, sub_zero]
    have h1 : H - 1 - 4 = H - 5 := by omega
    have h2 : H - 5 + 1 = H - 4 := by omega
    rw [h1, h2]
  rw [heq]
  set X := Complex.exp (-2 * z) ^ 2 * boxPoly (H - 5) 2 (Complex.exp (-2 * z))
  set A : ℂ := (((H - 3).choose 2 : Nat) : ℂ)
  set Y := corrOp 2 z fC (((H - 4 : Nat) : ℂ) * z)
  set B := z ^ 2 / 2
  have hX : ‖X - A‖ ≤ 12 * (H : ℝ) ^ 3 * ‖z‖ := by
    have ht := norm_Q2_boxPoly_2_taylor (H - 5) (z := z) (by
      have : ((H - 5 + 1 : Nat) : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show H - 5 + 1 ≤ H by omega)
      nlinarith [norm_nonneg z])
    rw [show H - 5 + 2 = H - 3 by omega] at ht
    have hle : ((H - 3 : Nat) : ℝ) ^ 3 ≤ (H : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.sub_le H 3)) 3
    exact ht.trans (by nlinarith [norm_nonneg z])
  have hY : ‖Y - B‖ ≤ 20 * (H : ℝ) * ‖z‖ ^ 3 := norm_corrOp2_taylor H (H - 4) hH6 (by omega) hz
  have hA : ‖A‖ ≤ (H : ℝ) ^ 2 := by
    unfold A; rw [Complex.norm_natCast]
    have : (H - 3).choose 2 ≤ H ^ 2 := by
      rw [Nat.choose_two_right]
      calc (H - 3) * (H - 3 - 1) / 2 ≤ (H - 3) * (H - 3 - 1) := Nat.div_le_self _ _
        _ ≤ H * H := Nat.mul_le_mul (Nat.sub_le H 3) (by omega)
        _ = H ^ 2 := (sq H).symm
    exact_mod_cast this
  have hB : ‖B‖ = ‖z‖ ^ 2 / 2 := by unfold B; rw [norm_div, norm_pow, Complex.norm_ofNat]
  rw [show X * Y - A * B = A * (Y - B) + (X - A) * B + (X - A) * (Y - B) by ring]
  have h1 : ‖A * (Y - B)‖ ≤ 20 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by
    rw [norm_mul]
    calc ‖A‖ * ‖Y - B‖ ≤ (H : ℝ) ^ 2 * (20 * (H : ℝ) * ‖z‖ ^ 3) :=
          mul_le_mul hA hY (norm_nonneg _) (by positivity)
      _ = 20 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by ring
  have h2 : ‖(X - A) * B‖ ≤ 6 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by
    rw [norm_mul, hB]
    calc ‖X - A‖ * (‖z‖ ^ 2 / 2) ≤ (12 * (H : ℝ) ^ 3 * ‖z‖) * (‖z‖ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hX (by positivity)
      _ = 6 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by ring
  have h3 : ‖(X - A) * (Y - B)‖ ≤ (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by
    rw [norm_mul]
    calc ‖X - A‖ * ‖Y - B‖ ≤ (12 * (H : ℝ) ^ 3 * ‖z‖) * (20 * (H : ℝ) * ‖z‖ ^ 3) :=
          mul_le_mul hX hY (norm_nonneg _) (by positivity)
      _ = 240 * ((H : ℝ) * ‖z‖) * ((H : ℝ) ^ 3 * ‖z‖ ^ 3) := by ring
      _ ≤ 240 * (1 / 1000) * ((H : ℝ) ^ 3 * ‖z‖ ^ 3) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by nlinarith only [show (0 : ℝ) ≤ (H : ℝ) ^ 3 * ‖z‖ ^ 3 by positivity]
  have ht1 := norm_add_le (A * (Y - B) + (X - A) * B) ((X - A) * (Y - B))
  have ht2 := norm_add_le (A * (Y - B)) ((X - A) * B)
  linarith only [ht1, ht2, h1, h2, h3, show (0 : ℝ) ≤ (H : ℝ) ^ 3 * ‖z‖ ^ 3 by positivity]

private lemma norm_corrArm5_taylor (H : Nat) (hH6 : 6 ≤ H) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (1000 * (H : ℝ))) :
    ‖corrArm H 5 z - ((((H - 4).choose 2 : Nat) : ℂ) * (-(5 / 2) * z ^ 2))‖ ≤
      400 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hHz : (H : ℝ) * ‖z‖ ≤ 1 / 1000 := by
    have := mul_le_mul_of_nonneg_left hz (le_of_lt hHpos)
    have heq : (H : ℝ) * (1 / (1000 * (H : ℝ))) = 1 / 1000 := by field_simp
    linarith
  have hz1 : ‖z‖ ≤ 1 / 1000 := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
    nlinarith [norm_nonneg z]
  have heq : corrArm H 5 z =
      (Complex.exp (-2 * z) ^ 2 * boxPoly (H - 6) 2 (Complex.exp (-2 * z))) *
        (corrOp 2 z fC (((H - 5 : Nat) : ℂ) * z) -
          Complex.exp (-(((H - 5 : Nat) : ℂ) * z)) * (1 - Complex.exp (-z)) * (1 - Complex.exp (-3 * z))) := by
    unfold corrArm
    simp only [show (5 : Nat) / 2 = 2 by omega, show (5 : Nat) % 2 = 1 by omega, ↓reduceIte,
      Finset.prod_range_succ, range_zero, prod_empty, one_mul, pow_zero, mul_one, pow_one]
    have h1 : H - 1 - 5 = H - 6 := by omega
    have h2 : H - 6 + 1 = H - 5 := by omega
    rw [h1, h2]
    congr 2
    have ha : Complex.exp (-z) ^ (H - 5) = Complex.exp (-(((H - 5 : Nat) : ℂ) * z)) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have hb : Complex.exp (-z) * Complex.exp (-2 * z) = Complex.exp (-3 * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [ha, hb]; ring
  rw [heq]
  set X := Complex.exp (-2 * z) ^ 2 * boxPoly (H - 6) 2 (Complex.exp (-2 * z))
  set A : ℂ := (((H - 4).choose 2 : Nat) : ℂ)
  set Y := corrOp 2 z fC (((H - 5 : Nat) : ℂ) * z) -
    Complex.exp (-(((H - 5 : Nat) : ℂ) * z)) * (1 - Complex.exp (-z)) * (1 - Complex.exp (-3 * z))
  set B := -(5 / 2 : ℂ) * z ^ 2
  have hX : ‖X - A‖ ≤ 12 * (H : ℝ) ^ 3 * ‖z‖ := by
    have ht := norm_Q2_boxPoly_2_taylor (H - 6) (z := z) (by
      have : ((H - 6 + 1 : Nat) : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show H - 6 + 1 ≤ H by omega)
      nlinarith [norm_nonneg z])
    rw [show H - 6 + 2 = H - 4 by omega] at ht
    have hle : ((H - 4 : Nat) : ℝ) ^ 3 ≤ (H : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.sub_le H 4)) 3
    exact ht.trans (by nlinarith [norm_nonneg z])
  have hodd5 : ‖Complex.exp (-(((H - 5 : Nat) : ℂ) * z)) * (1 - Complex.exp (-z)) * (1 - Complex.exp (-3 * z)) -
      3 * z ^ 2‖ ≤ 100 * (H : ℝ) * ‖z‖ ^ 3 := by
    set E0 := Complex.exp (-(((H - 5 : Nat) : ℂ) * z))
    set E1 := 1 - Complex.exp (-z)
    set E3 := 1 - Complex.exp (-3 * z)
    have hE0 : ‖E0 - 1‖ ≤ 3 * (H : ℝ) * ‖z‖ := by
      have harg : ‖-(((H - 5 : Nat) : ℂ) * z)‖ ≤ 1 := by
        rw [norm_neg, norm_mul, Complex.norm_natCast]
        have : ((H - 5 : Nat) : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Nat.sub_le H 5)
        nlinarith [norm_nonneg z]
      have hb := norm_exp_sub_one_le harg
      rw [norm_neg, norm_mul, Complex.norm_natCast] at hb
      have : ((H - 5 : Nat) : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Nat.sub_le H 5)
      exact hb.trans (by nlinarith [norm_nonneg z])
    have hE1 : ‖E1 - z‖ ≤ 3 * ‖z‖ ^ 2 := by
      have hb := norm_exp_sub_linear_le (w := -z) (by rw [norm_neg]; linarith)
      rw [show E1 - z = -(Complex.exp (-z) - 1 - (-z)) by unfold E1; ring, norm_neg]
      rwa [norm_neg] at hb
    have hE3 : ‖E3 - 3 * z‖ ≤ 27 * ‖z‖ ^ 2 := by
      have harg : ‖-3 * z‖ ≤ 1 := by rw [norm_mul, norm_neg, Complex.norm_ofNat]; linarith
      have hb := norm_exp_sub_linear_le harg
      rw [show E3 - 3 * z = -(Complex.exp (-3 * z) - 1 - (-3 * z)) by unfold E3; ring, norm_neg]
      rw [norm_mul, norm_neg, Complex.norm_ofNat, mul_pow] at hb
      linarith [show 3 * (3 ^ 2 * ‖z‖ ^ 2) = 27 * ‖z‖ ^ 2 by ring]
    have hE1_n : ‖E1‖ ≤ 2 * ‖z‖ := by
      have : E1 = z + (E1 - z) := by ring
      rw [this]
      exact (norm_add_le _ _).trans (by nlinarith only [hE1, hz1, norm_nonneg z])
    have hE3_n : ‖E3‖ ≤ 4 * ‖z‖ := by
      have : E3 = 3 * z + (E3 - 3 * z) := by ring
      rw [this]
      have h3z : ‖3 * z‖ = 3 * ‖z‖ := by rw [norm_mul, Complex.norm_ofNat]
      exact (norm_add_le _ _).trans (by nlinarith only [hE3, h3z, hz1, norm_nonneg z])
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
    have hdec : E0 * E1 * E3 - 3 * z ^ 2 =
        (E0 - 1) * E1 * E3 + (E1 - z) * E3 + z * (E3 - 3 * z) := by ring
    rw [hdec]
    have ha : ‖(E0 - 1) * E1 * E3‖ ≤ 24 * (H : ℝ) * ‖z‖ ^ 3 := by
      rw [norm_mul, norm_mul]
      have hp : ‖E0 - 1‖ * ‖E1‖ ≤ (3 * (H : ℝ) * ‖z‖) * (2 * ‖z‖) :=
        mul_le_mul hE0 hE1_n (norm_nonneg _) (by positivity)
      calc ‖E0 - 1‖ * ‖E1‖ * ‖E3‖ ≤ ((3 * (H : ℝ) * ‖z‖) * (2 * ‖z‖)) * (4 * ‖z‖) :=
            mul_le_mul hp hE3_n (norm_nonneg _) (by positivity)
        _ = 24 * (H : ℝ) * ‖z‖ ^ 3 := by ring
    have hb : ‖(E1 - z) * E3‖ ≤ 12 * (H : ℝ) * ‖z‖ ^ 3 := by
      rw [norm_mul]
      have : ‖E1 - z‖ * ‖E3‖ ≤ (3 * ‖z‖ ^ 2) * (4 * ‖z‖) :=
        mul_le_mul hE1 hE3_n (norm_nonneg _) (by positivity)
      nlinarith only [this, hH1, pow_nonneg (norm_nonneg z) 3]
    have hc : ‖z * (E3 - 3 * z)‖ ≤ 27 * (H : ℝ) * ‖z‖ ^ 3 := by
      rw [norm_mul]
      have : ‖z‖ * ‖E3 - 3 * z‖ ≤ ‖z‖ * (27 * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hE3 (norm_nonneg z)
      nlinarith only [this, hH1, pow_nonneg (norm_nonneg z) 3]
    have ht1 := norm_add_le ((E0 - 1) * E1 * E3 + (E1 - z) * E3) (z * (E3 - 3 * z))
    have ht2 := norm_add_le ((E0 - 1) * E1 * E3) ((E1 - z) * E3)
    linarith only [ht1, ht2, ha, hb, hc, show (0 : ℝ) ≤ (H : ℝ) * ‖z‖ ^ 3 by positivity]
  have hY : ‖Y - B‖ ≤ 120 * (H : ℝ) * ‖z‖ ^ 3 := by
    have hrew : Y - B = (corrOp 2 z fC (((H - 5 : Nat) : ℂ) * z) - z ^ 2 / 2) -
        (Complex.exp (-(((H - 5 : Nat) : ℂ) * z)) * (1 - Complex.exp (-z)) * (1 - Complex.exp (-3 * z)) - 3 * z ^ 2) := by
      unfold Y B; ring
    rw [hrew]
    exact (norm_sub_le _ _).trans (by linarith only [norm_corrOp2_taylor H (H - 5) hH6 (by omega) hz, hodd5])
  have hA : ‖A‖ ≤ (H : ℝ) ^ 2 := by
    unfold A; rw [Complex.norm_natCast]
    have : (H - 4).choose 2 ≤ H ^ 2 := by
      rw [Nat.choose_two_right]
      calc (H - 4) * (H - 4 - 1) / 2 ≤ (H - 4) * (H - 4 - 1) := Nat.div_le_self _ _
        _ ≤ H * H := Nat.mul_le_mul (Nat.sub_le H 4) (by omega)
        _ = H ^ 2 := (sq H).symm
    exact_mod_cast this
  have hB : ‖B‖ = (5 / 2 : ℝ) * ‖z‖ ^ 2 := by
    unfold B; rw [norm_mul, norm_neg, norm_div, Complex.norm_ofNat, Complex.norm_ofNat, norm_pow]
  rw [show X * Y - A * B = A * (Y - B) + (X - A) * B + (X - A) * (Y - B) by ring]
  have h1 : ‖A * (Y - B)‖ ≤ 120 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by
    rw [norm_mul]
    calc ‖A‖ * ‖Y - B‖ ≤ (H : ℝ) ^ 2 * (120 * (H : ℝ) * ‖z‖ ^ 3) :=
          mul_le_mul hA hY (norm_nonneg _) (by positivity)
      _ = 120 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by ring
  have h2 : ‖(X - A) * B‖ ≤ 30 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by
    rw [norm_mul, hB]
    calc ‖X - A‖ * ((5 / 2 : ℝ) * ‖z‖ ^ 2) ≤ (12 * (H : ℝ) ^ 3 * ‖z‖) * ((5 / 2 : ℝ) * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hX (by positivity)
      _ = 30 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by ring
  have h3 : ‖(X - A) * (Y - B)‖ ≤ 2 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by
    rw [norm_mul]
    calc ‖X - A‖ * ‖Y - B‖ ≤ (12 * (H : ℝ) ^ 3 * ‖z‖) * (120 * (H : ℝ) * ‖z‖ ^ 3) :=
          mul_le_mul hX hY (norm_nonneg _) (by positivity)
      _ = 1440 * ((H : ℝ) * ‖z‖) * ((H : ℝ) ^ 3 * ‖z‖ ^ 3) := by ring
      _ ≤ 1440 * (1 / 1000) * ((H : ℝ) ^ 3 * ‖z‖ ^ 3) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 2 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by nlinarith only [show (0 : ℝ) ≤ (H : ℝ) ^ 3 * ‖z‖ ^ 3 by positivity]
  have ht1 := norm_add_le (A * (Y - B) + (X - A) * B) ((X - A) * (Y - B))
  have ht2 := norm_add_le (A * (Y - B)) ((X - A) * B)
  linarith only [ht1, ht2, h1, h2, h3, show (0 : ℝ) ≤ (H : ℝ) ^ 3 * ‖z‖ ^ 3 by positivity]

/-- Exact Taylor expansion of `corrH H z` through `z^2` for `H ≥ 6`, `0 < z.re`, `‖z‖ ≤ 1 / (1000 * H)`:
`‖corrH H z - (z + (2 * H - 11) * z^2)‖ ≤ 2000000000 * H^3 * ‖z‖^3`. -/
theorem norm_corrH_taylor (H : Nat) (hH6 : 6 ≤ H) {z : ℂ} (hzre : 0 < z.re)
    (hz : ‖z‖ ≤ 1 / (1000 * (H : ℝ))) :
    ‖corrH H z - (z + (2 * (H : ℂ) - 11) * z ^ 2)‖ ≤ 2000000000 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by
  have hsplit : corrH H z =
      corrArm H 0 z + corrArm H 1 z + corrArm H 2 z + corrArm H 3 z + corrArm H 4 z + corrArm H 5 z +
        ∑ a ∈ Ico 6 H, corrArm H a z := by
    unfold corrH
    have hunion : range H = range 6 ∪ Ico 6 H := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (range 6) (Ico 6 H) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
    rw [hunion, Finset.sum_union hdisj]
    have h6 : ∑ a ∈ range 6, corrArm H a z =
        corrArm H 0 z + corrArm H 1 z + corrArm H 2 z + corrArm H 3 z + corrArm H 4 z + corrArm H 5 z := by
      simp [Finset.sum_range_succ]
    rw [h6]
  set H1 : ℂ := ((H - 1 : Nat) : ℂ)
  set H2 : ℂ := ((H - 2 : Nat) : ℂ)
  set H3 : ℂ := ((H - 3 : Nat) : ℂ)
  have hH1_eq : H1 = (H : ℂ) - 1 := by unfold H1; rw [Nat.cast_sub (by omega)]; simp
  have hH2_eq : H2 = (H : ℂ) - 2 := by unfold H2; rw [Nat.cast_sub (by omega)]; simp
  have hH3_eq : H3 = (H : ℂ) - 3 := by unfold H3; rw [Nat.cast_sub (by omega)]; simp
  have harm0 := norm_corrArm0_taylor H hH6 hz
  have harm1 : ‖corrArm H 1 z - (-1 / 2 + 3 * H1 / 4 * z - H1 ^ 2 / 2 * z ^ 2)‖ ≤
      9 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := norm_corrArm1_taylor H hH6 hz
  have harm2 : ‖corrArm H 2 z - (H2 / 4 * z - H2 * (H2 + 1) / 4 * z ^ 2)‖ ≤
      100 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := norm_corrArm2_taylor H hH6 hz
  have harm3 : ‖corrArm H 3 z - (-(3 / 4) * H3 * z + (H3 * (H3 + 1 / 2) + 3 / 4 * H3 * (H3 + 1)) * z ^ 2)‖ ≤
      400 * (H : ℝ) ^ 3 * ‖z‖ ^ 3 := norm_corrArm3_taylor H hH6 hz
  have harm4 := norm_corrArm4_taylor H hH6 hz
  have harm5 := norm_corrArm5_taylor H hH6 hz
  -- Algebraic sum of the 6 polynomial approximations equals z + (2*H - 11)*z^2!
  have hch3 : (((H - 3).choose 2 : Nat) : ℂ) = ((H : ℂ) - 3) * ((H : ℂ) - 4) / 2 := by
    have hnat : 2 * (H - 3).choose 2 = (H - 3) * (H - 4) := by
      rw [Nat.choose_two_right, show H - 3 - 1 = H - 4 by omega]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (H - 3)).two_dvd
    have hC : (2 : ℂ) * (((H - 3).choose 2 : Nat) : ℂ) = ((H - 3 : Nat) : ℂ) * ((H - 4 : Nat) : ℂ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hC
    push_cast at hC
    linear_combination hC / 2
  have hch4 : (((H - 4).choose 2 : Nat) : ℂ) = ((H : ℂ) - 4) * ((H : ℂ) - 5) / 2 := by
    have hnat : 2 * (H - 4).choose 2 = (H - 4) * (H - 5) := by
      rw [Nat.choose_two_right, show H - 4 - 1 = H - 5 by omega]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (H - 4)).two_dvd
    have hC : (2 : ℂ) * (((H - 4).choose 2 : Nat) : ℂ) = ((H - 4 : Nat) : ℂ) * ((H - 5 : Nat) : ℂ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hC
    push_cast at hC
    linear_combination hC / 2
  have hpoly_sum :
      (1 / 2 - (H : ℂ) / 4 * z) +
      (-1 / 2 + 3 * H1 / 4 * z - H1 ^ 2 / 2 * z ^ 2) +
      (H2 / 4 * z - H2 * (H2 + 1) / 4 * z ^ 2) +
      (-(3 / 4) * H3 * z + (H3 * (H3 + 1 / 2) + 3 / 4 * H3 * (H3 + 1)) * z ^ 2) +
      ((((H - 3).choose 2 : Nat) : ℂ) * (z ^ 2 / 2)) +
      ((((H - 4).choose 2 : Nat) : ℂ) * (-(5 / 2) * z ^ 2)) =
      z + (2 * (H : ℂ) - 11) * z ^ 2 := by
    rw [hH1_eq, hH2_eq, hH3_eq, hch3, hch4]
    ring
  rw [hsplit, ← hpoly_sum]
  have hregrp :
      (corrArm H 0 z + corrArm H 1 z + corrArm H 2 z + corrArm H 3 z + corrArm H 4 z + corrArm H 5 z +
        ∑ a ∈ Ico 6 H, corrArm H a z) -
      ((1 / 2 - (H : ℂ) / 4 * z) +
       (-1 / 2 + 3 * H1 / 4 * z - H1 ^ 2 / 2 * z ^ 2) +
       (H2 / 4 * z - H2 * (H2 + 1) / 4 * z ^ 2) +
       (-(3 / 4) * H3 * z + (H3 * (H3 + 1 / 2) + 3 / 4 * H3 * (H3 + 1)) * z ^ 2) +
       ((((H - 3).choose 2 : Nat) : ℂ) * (z ^ 2 / 2)) +
       ((((H - 4).choose 2 : Nat) : ℂ) * (-(5 / 2) * z ^ 2))) =
      (corrArm H 0 z - (1 / 2 - (H : ℂ) / 4 * z)) +
      (corrArm H 1 z - (-1 / 2 + 3 * H1 / 4 * z - H1 ^ 2 / 2 * z ^ 2)) +
      (corrArm H 2 z - (H2 / 4 * z - H2 * (H2 + 1) / 4 * z ^ 2)) +
      (corrArm H 3 z - (-(3 / 4) * H3 * z + (H3 * (H3 + 1 / 2) + 3 / 4 * H3 * (H3 + 1)) * z ^ 2)) +
      (corrArm H 4 z - ((((H - 3).choose 2 : Nat) : ℂ) * (z ^ 2 / 2))) +
      (corrArm H 5 z - ((((H - 4).choose 2 : Nat) : ℂ) * (-(5 / 2) * z ^ 2))) +
      ∑ a ∈ Ico 6 H, corrArm H a z := by ring
  rw [hregrp]
  have htail := norm_corrTail_le H hzre hz
  have hnn : 0 ≤ (H : ℝ) ^ 3 * ‖z‖ ^ 3 := by positivity
  set E0 := corrArm H 0 z - (1 / 2 - (H : ℂ) / 4 * z)
  set E1 := corrArm H 1 z - (-1 / 2 + 3 * H1 / 4 * z - H1 ^ 2 / 2 * z ^ 2)
  set E2 := corrArm H 2 z - (H2 / 4 * z - H2 * (H2 + 1) / 4 * z ^ 2)
  set E3 := corrArm H 3 z - (-(3 / 4) * H3 * z + (H3 * (H3 + 1 / 2) + 3 / 4 * H3 * (H3 + 1)) * z ^ 2)
  set E4 := corrArm H 4 z - ((((H - 3).choose 2 : Nat) : ℂ) * (z ^ 2 / 2))
  set E5 := corrArm H 5 z - ((((H - 4).choose 2 : Nat) : ℂ) * (-(5 / 2) * z ^ 2))
  set E6 := ∑ a ∈ Ico 6 H, corrArm H a z
  have t1 := norm_add_le (E0 + E1 + E2 + E3 + E4 + E5) E6
  have t2 := norm_add_le (E0 + E1 + E2 + E3 + E4) E5
  have t3 := norm_add_le (E0 + E1 + E2 + E3) E4
  have t4 := norm_add_le (E0 + E1 + E2) E3
  have t5 := norm_add_le (E0 + E1) E2
  have t6 := norm_add_le E0 E1
  change ‖E0 + E1 + E2 + E3 + E4 + E5 + E6‖ ≤ _
  change ‖E0‖ ≤ _ at harm0
  change ‖E1‖ ≤ _ at harm1
  change ‖E2‖ ≤ _ at harm2
  change ‖E3‖ ≤ _ at harm3
  change ‖E4‖ ≤ _ at harm4
  change ‖E5‖ ≤ _ at harm5
  change ‖E6‖ ≤ _ at htail
  linarith only [t1, t2, t3, t4, t5, t6, harm0, harm1, harm2, harm3, harm4, harm5, htail, hnn]

/-! ## Section 5: Telescoping `refH k z - refH (k + 1) z` and the major/minor arc bounds on `deltaK` -/

/-- The Laurent coefficients `D_a, D_e, D_f` for odd `k` in `ℂ`. -/
@[expose] noncomputable def DaC (k : Nat) : ℂ := -1 / (2 * ((k : ℂ) * ((k : ℂ) + 1)))
@[expose] noncomputable def DeC (k : Nat) : ℂ := 1 / 2 - DaC k / 2
@[expose] noncomputable def DfC (k : Nat) : ℂ := -(k : ℂ) / 4 - 1 / 12 - DaC k / 12

/-- The function `Δ_k(q) = (R_k(q) - R_{k+1}(q)) - (D_a/(1 - q) + D_e + D_f (1 - q))`, with the odd-`k`
formulas for `D_a, D_e, D_f` at every `k`. For odd `k ≥ 3` it is the Laurent remainder of
`R_k - R_{k+1}` at `q = 1`. -/
@[expose] noncomputable def deltaK (k : Nat) (q : ℂ) : ℂ :=
  (RH_cplx k q - RH_cplx (k + 1) q) - (DaC k / (1 - q) + DeC k + DfC k * (1 - q))

lemma refH_diff_odd (k : Nat) (hodd : k % 2 = 1) (z : ℂ) :
    let m : Nat := (k + 1) / 2
    let g : Nat → ℂ := fun r => Complex.exp (-2 * (r : ℂ) * z) / (1 - Complex.exp (-2 * (r : ℂ) * z))
    refH k z - refH (k + 1) z = g m - g (k + 1) - g k := by
  intro m g
  unfold refH
  have hk1 : 1 ≤ k := by omega
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  -- Split ∑_{a < n+1} at last term a = n, and ∑_{a < n+2} at first two terms a = 0, 1
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ']
  have hshift :
      ∑ a ∈ range n,
        Complex.exp (-2 * ((n + 1 + 1 - (a + 1 + 1 + 1) / 2 : Nat) : ℂ) * z) /
          (1 - Complex.exp (-2 * ((n + 1 + 1 - (a + 1 + 1 + 1) / 2 : Nat) : ℂ) * z)) =
      ∑ a ∈ range n,
        Complex.exp (-2 * ((n + 1 - (a + 1) / 2 : Nat) : ℂ) * z) /
          (1 - Complex.exp (-2 * ((n + 1 - (a + 1) / 2 : Nat) : ℂ) * z)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have : n + 1 + 1 - (a + 1 + 1 + 1) / 2 = n + 1 - (a + 1) / 2 := by omega
    rw [this]
  rw [hshift]
  have hlast : n + 1 - (n + 1) / 2 = m := by unfold m; omega
  have h0 : n + 1 + 1 - (0 + 1) / 2 = n + 1 + 1 := by omega
  have h1 : n + 1 + 1 - (0 + 1 + 1) / 2 = n + 1 := by omega
  rw [hlast, h0, h1]
  unfold g
  ring

/-- **Major-arc bound on `deltaK k (exp (-z))`**: for every odd `k ≥ 6`, `0 < z.re`, and
`‖z‖ ≤ 1 / (1000 * (k + 1))`, `‖deltaK k (exp (-z))‖ ≤ 2 * 10^10 * (k * ‖z‖^2 + k^3 * ‖z‖^3)`. -/
theorem norm_deltaK_major (k : Nat) (hodd : k % 2 = 1) (hk6 : 6 ≤ k) {z : ℂ} (hzre : 0 < z.re)
    (hz : ‖z‖ ≤ 1 / (1000 * ((k : ℝ) + 1))) :
    ‖deltaK k (Complex.exp (-z))‖ ≤ 20000000000 * ((k : ℝ) * ‖z‖ ^ 2 + (k : ℝ) ^ 3 * ‖z‖ ^ 3) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hk1z : ((k : ℝ) + 1) * ‖z‖ ≤ 1 / 1000 := by
    have := mul_le_mul_of_nonneg_left hz (le_of_lt hk1pos)
    have heq : ((k : ℝ) + 1) * (1 / (1000 * ((k : ℝ) + 1))) = 1 / 1000 := by field_simp
    linarith
  have hkz_le : ‖z‖ ≤ 1 / (1000 * (k : ℝ)) := by
    apply le_trans hz
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hz_le14 : ‖z‖ ≤ 1 / 4 := by nlinarith [norm_nonneg z]
  have hz0 : z ≠ 0 := by intro h; rw [h, Complex.zero_re] at hzre; linarith
  -- Expand RH_cplx k - RH_cplx (k+1) = (refH k - refH (k+1)) + (corrH k - corrH (k+1))
  rw [deltaK, RH_cplx_eq_ref_add_corr k hzre, RH_cplx_eq_ref_add_corr (k + 1) hzre]
  -- 1. Telescoping refH k z - refH (k+1) z = g(m) - g(k+1) - g(k), m = (k+1)/2
  set m : Nat := (k + 1) / 2
  have hm_eq : (2 : ℂ) * (m : ℂ) = (k : ℂ) + 1 := by
    have hnat : 2 * m = k + 1 := by unfold m; omega
    exact_mod_cast hnat
  have hm_le : (m : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (show m ≤ k + 1 by unfold m; omega)
  let g : Nat → ℂ := fun r => Complex.exp (-2 * (r : ℂ) * z) / (1 - Complex.exp (-2 * (r : ℂ) * z))
  have href_diff : refH k z - refH (k + 1) z = g m - g (k + 1) - g k :=
    refH_diff_odd k hodd z
  have hg_err : ∀ r : Nat, 1 ≤ r → r ≤ k + 1 →
      ‖g r - (1 / (2 * (r : ℂ) * z) - 1 / 2 + 2 * (r : ℂ) * z / 12)‖ ≤
        240 * ((k : ℝ) + 1) ^ 3 * ‖z‖ ^ 3 := by
    intro r hr1 hrk
    set w := 2 * (r : ℂ) * z
    have hrR : (r : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hrk
    have hw0 : w ≠ 0 := by
      unfold w; apply mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast (show r ≠ 0 by omega))) hz0
    have hwn : ‖w‖ ≤ 1 / 4 := by
      unfold w; rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
      nlinarith [norm_nonneg z]
    have ht := norm_exp_div_one_sub_exp_taylor hw0 hwn
    have hgeq : g r = Complex.exp (-w) / (1 - Complex.exp (-w)) := by
      unfold g w
      have harg : -2 * (r : ℂ) * z = -(2 * (r : ℂ) * z) := by ring
      rw [harg]
    rw [← hgeq] at ht
    have hw3 : ‖w‖ ^ 3 ≤ 8 * ((k : ℝ) + 1) ^ 3 * ‖z‖ ^ 3 := by
      unfold w; rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
      have h1 : 2 * (r : ℝ) * ‖z‖ ≤ 2 * ((k : ℝ) + 1) * ‖z‖ := by nlinarith [norm_nonneg z]
      calc (2 * (r : ℝ) * ‖z‖) ^ 3 ≤ (2 * ((k : ℝ) + 1) * ‖z‖) ^ 3 :=
            pow_le_pow_left₀ (by positivity) h1 3
        _ = 8 * ((k : ℝ) + 1) ^ 3 * ‖z‖ ^ 3 := by ring
    exact ht.trans (by linarith)
  have hgm := hg_err m (by unfold m; omega) (by unfold m; omega)
  have hgk1 := hg_err (k + 1) (by omega) le_rfl
  have hgk := hg_err k (by omega) (by omega)
  -- Exact Laurent polynomial match for odd k:
  have hDa_match : 1 / (2 * (m : ℂ) * z) - 1 / (2 * ((k + 1 : Nat) : ℂ) * z) - 1 / (2 * (k : ℂ) * z) =
      DaC k / z := by
    unfold DaC
    have hk0C : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hk1C : (k : ℂ) + 1 ≠ 0 := by
      have : ((k + 1 : Nat) : ℂ) ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
      simpa using this
    have hmC : (m : ℂ) = ((k : ℂ) + 1) / 2 := by linear_combination hm_eq / 2
    rw [hmC]; push_cast
    field_simp
    ring
  have hconst_match : (-(1 / 2 : ℂ) - (-(1 / 2)) - (-(1 / 2))) = DaC k / 2 + DeC k := by
    unfold DeC; ring
  have hlin_match : (2 * (m : ℂ) * z / 12 - 2 * ((k + 1 : Nat) : ℂ) * z / 12 - 2 * (k : ℂ) * z / 12) =
      (DaC k / 12 + DfC k) * z := by
    unfold DfC
    have hmC : (m : ℂ) = ((k : ℂ) + 1) / 2 := by linear_combination hm_eq / 2
    rw [hmC]; push_cast
    ring
  -- Also expand DaC k / (1 - exp (-z)) + DeC k + DfC k * (1 - exp (-z))
  have h1sub : ‖1 / (1 - Complex.exp (-z)) - (1 / z + 1 / 2 + z / 12)‖ ≤ 30 * ‖z‖ ^ 3 :=
    norm_one_div_one_sub_exp_taylor hz0 hz_le14
  have hDa_norm : ‖DaC k‖ ≤ 1 := by
    unfold DaC
    rw [norm_div, norm_neg, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
    have h1 : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
      have : (k : ℂ) + 1 = ((k + 1 : Nat) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]; push_cast; rfl
    rw [h1]
    have hk6R : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
    have hden : 1 ≤ 2 * ((k : ℝ) * ((k : ℝ) + 1)) := by nlinarith only [hk6R]
    exact div_le_one_of_le₀ hden (by positivity)
  have hDf_norm : ‖DfC k‖ ≤ (k : ℝ) := by
    unfold DfC
    have hk6R : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
    calc ‖-(k : ℂ) / 4 - 1 / 12 - DaC k / 12‖
        ≤ ‖-(k : ℂ) / 4 - 1 / 12‖ + ‖DaC k / 12‖ := norm_sub_le _ _
      _ ≤ ‖-(k : ℂ) / 4‖ + ‖(1 / 12 : ℂ)‖ + ‖DaC k / 12‖ := by
          linarith [norm_sub_le (-(k : ℂ) / 4) (1 / 12 : ℂ)]
      _ = (k : ℝ) / 4 + 1 / 12 + ‖DaC k‖ / 12 := by
          rw [norm_div, norm_neg, Complex.norm_natCast, Complex.norm_ofNat,
            norm_div, norm_one, Complex.norm_ofNat, norm_div, Complex.norm_ofNat]
      _ ≤ (k : ℝ) := by linarith
  have h1exp_lin : ‖(1 - Complex.exp (-z)) - z‖ ≤ 3 * ‖z‖ ^ 2 := by
    have hb := norm_exp_sub_linear_le (w := -z) (by rw [norm_neg]; linarith)
    rw [show (1 - Complex.exp (-z)) - z = -(Complex.exp (-z) - 1 - (-z)) by ring, norm_neg]
    rwa [norm_neg] at hb
  -- Combine refH_diff + corrH_diff - Laurent!
  have hcorr_k := norm_corrH_taylor k hk6 hzre hkz_le
  have hcorr_k1 := norm_corrH_taylor (k + 1) (by omega) hzre (by simpa using hz)
  have hregrp :
      (refH k z + corrH k z - (refH (k + 1) z + corrH (k + 1) z)) -
        (DaC k / (1 - Complex.exp (-z)) + DeC k + DfC k * (1 - Complex.exp (-z))) =
      ((g m - (1 / (2 * (m : ℂ) * z) - 1 / 2 + 2 * (m : ℂ) * z / 12)) -
       (g (k + 1) - (1 / (2 * ((k + 1 : Nat) : ℂ) * z) - 1 / 2 + 2 * ((k + 1 : Nat) : ℂ) * z / 12)) -
       (g k - (1 / (2 * (k : ℂ) * z) - 1 / 2 + 2 * (k : ℂ) * z / 12))) +
      (corrH k z - (z + (2 * (k : ℂ) - 11) * z ^ 2)) -
      (corrH (k + 1) z - (z + (2 * ((k + 1 : Nat) : ℂ) - 11) * z ^ 2)) -
      2 * z ^ 2 -
      DaC k * (1 / (1 - Complex.exp (-z)) - (1 / z + 1 / 2 + z / 12)) -
      DfC k * ((1 - Complex.exp (-z)) - z) := by
    have hbase : refH k z - refH (k + 1) z = g m - g (k + 1) - g k := href_diff
    have hlin_sum :
        (1 / (2 * (m : ℂ) * z) - 1 / 2 + 2 * (m : ℂ) * z / 12) -
        (1 / (2 * ((k + 1 : Nat) : ℂ) * z) - 1 / 2 + 2 * ((k + 1 : Nat) : ℂ) * z / 12) -
        (1 / (2 * (k : ℂ) * z) - 1 / 2 + 2 * (k : ℂ) * z / 12) =
        DaC k * (1 / z + 1 / 2 + z / 12) + DeC k + DfC k * z := by
      have h1 := hDa_match
      have h2 := hconst_match
      have h3 := hlin_match
      linear_combination h1 + h2 + h3
    have h2z2 : (z + (2 * (k : ℂ) - 11) * z ^ 2) - (z + (2 * ((k + 1 : Nat) : ℂ) - 11) * z ^ 2) =
        -2 * z ^ 2 := by push_cast; ring
    have hdiv : DaC k / (1 - Complex.exp (-z)) = DaC k * (1 / (1 - Complex.exp (-z))) := by ring
    rw [hdiv]
    linear_combination hbase + hlin_sum + h2z2
  rw [hregrp]
  have hk1_cubed : ((k : ℝ) + 1) ^ 3 ≤ 2 * (k : ℝ) ^ 3 := by
    have hk6R : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
    nlinarith [sq_nonneg ((k : ℝ) - 6)]
  have hE1 : ‖(g m - (1 / (2 * (m : ℂ) * z) - 1 / 2 + 2 * (m : ℂ) * z / 12)) -
      (g (k + 1) - (1 / (2 * ((k + 1 : Nat) : ℂ) * z) - 1 / 2 + 2 * ((k + 1 : Nat) : ℂ) * z / 12)) -
      (g k - (1 / (2 * (k : ℂ) * z) - 1 / 2 + 2 * (k : ℂ) * z / 12))‖ ≤
      1440 * (k : ℝ) ^ 3 * ‖z‖ ^ 3 := by
    have t1 := norm_sub_le ((g m - (1 / (2 * (m : ℂ) * z) - 1 / 2 + 2 * (m : ℂ) * z / 12)) -
      (g (k + 1) - (1 / (2 * ((k + 1 : Nat) : ℂ) * z) - 1 / 2 + 2 * ((k + 1 : Nat) : ℂ) * z / 12)))
      (g k - (1 / (2 * (k : ℂ) * z) - 1 / 2 + 2 * (k : ℂ) * z / 12))
    have t2 := norm_sub_le (g m - (1 / (2 * (m : ℂ) * z) - 1 / 2 + 2 * (m : ℂ) * z / 12))
      (g (k + 1) - (1 / (2 * ((k + 1 : Nat) : ℂ) * z) - 1 / 2 + 2 * ((k + 1 : Nat) : ℂ) * z / 12))
    nlinarith [pow_nonneg (norm_nonneg z) 3]
  have hE3 : ‖corrH (k + 1) z - (z + (2 * ((k + 1 : Nat) : ℂ) - 11) * z ^ 2)‖ ≤
      4000000000 * (k : ℝ) ^ 3 * ‖z‖ ^ 3 := by
    have hcast : ((k + 1 : Nat) : ℝ) ^ 3 = ((k : ℝ) + 1) ^ 3 := by push_cast; ring
    rw [hcast] at hcorr_k1
    nlinarith [pow_nonneg (norm_nonneg z) 3]
  have hE4 : ‖2 * z ^ 2‖ ≤ 2 * (k : ℝ) * ‖z‖ ^ 2 := by
    rw [norm_mul, Complex.norm_ofNat, norm_pow]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith [pow_nonneg (norm_nonneg z) 2]
  have hE5 : ‖DaC k * (1 / (1 - Complex.exp (-z)) - (1 / z + 1 / 2 + z / 12))‖ ≤
      30 * (k : ℝ) ^ 3 * ‖z‖ ^ 3 := by
    rw [norm_mul]
    have h1 : ‖DaC k‖ * ‖1 / (1 - Complex.exp (-z)) - (1 / z + 1 / 2 + z / 12)‖ ≤ 30 * ‖z‖ ^ 3 := by
      calc ‖DaC k‖ * ‖1 / (1 - Complex.exp (-z)) - (1 / z + 1 / 2 + z / 12)‖
          ≤ 1 * (30 * ‖z‖ ^ 3) := mul_le_mul hDa_norm h1sub (norm_nonneg _) (by norm_num)
        _ = 30 * ‖z‖ ^ 3 := one_mul _
    have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith
    nlinarith [pow_nonneg (norm_nonneg z) 3]
  have hE6 : ‖DfC k * ((1 - Complex.exp (-z)) - z)‖ ≤ 3 * (k : ℝ) * ‖z‖ ^ 2 := by
    rw [norm_mul]
    calc ‖DfC k‖ * ‖(1 - Complex.exp (-z)) - z‖ ≤ (k : ℝ) * (3 * ‖z‖ ^ 2) :=
          mul_le_mul hDf_norm h1exp_lin (norm_nonneg _) (le_of_lt hkpos)
      _ = 3 * (k : ℝ) * ‖z‖ ^ 2 := by ring
  -- Combine all 6 error norms by triangle inequality
  set T1 := (g m - (1 / (2 * (m : ℂ) * z) - 1 / 2 + 2 * (m : ℂ) * z / 12)) -
      (g (k + 1) - (1 / (2 * ((k + 1 : Nat) : ℂ) * z) - 1 / 2 + 2 * ((k + 1 : Nat) : ℂ) * z / 12)) -
      (g k - (1 / (2 * (k : ℂ) * z) - 1 / 2 + 2 * (k : ℂ) * z / 12))
  set T2 := corrH k z - (z + (2 * (k : ℂ) - 11) * z ^ 2)
  set T3 := corrH (k + 1) z - (z + (2 * ((k + 1 : Nat) : ℂ) - 11) * z ^ 2)
  set T4 := (2 : ℂ) * z ^ 2
  set T5 := DaC k * (1 / (1 - Complex.exp (-z)) - (1 / z + 1 / 2 + z / 12))
  set T6 := DfC k * ((1 - Complex.exp (-z)) - z)
  have s1 := norm_sub_le (T1 + T2 - T3 - T4 - T5) T6
  have s2 := norm_sub_le (T1 + T2 - T3 - T4) T5
  have s3 := norm_sub_le (T1 + T2 - T3) T4
  have s4 := norm_sub_le (T1 + T2) T3
  have s5 := norm_add_le T1 T2
  have hnn2 : 0 ≤ (k : ℝ) * ‖z‖ ^ 2 := by positivity
  have hnn3 : 0 ≤ (k : ℝ) ^ 3 * ‖z‖ ^ 3 := by positivity
  change ‖T1 + T2 - T3 - T4 - T5 - T6‖ ≤ _
  change ‖T1‖ ≤ _ at hE1
  change ‖T2‖ ≤ _ at hcorr_k
  change ‖T3‖ ≤ _ at hE3
  change ‖T4‖ ≤ _ at hE4
  change ‖T5‖ ≤ _ at hE5
  change ‖T6‖ ≤ _ at hE6
  linarith only [s1, s2, s3, s4, s5, hE1, hcorr_k, hE3, hE4, hE5, hE6, hnn2, hnn3]

/-- **Minor-arc bound on `deltaK k (exp (-t + I * θ))`**: for every odd `k ≥ 6`, `0 < t ≤ 1`,
`‖deltaK k (exp (-t + I * θ))‖ ≤ 100 * 4^k / t`. -/
theorem norm_deltaK_minor (k : Nat) (hk6 : 6 ≤ k) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (θ : ℝ) :
    ‖deltaK k (Complex.exp (-(t : ℂ) + Complex.I * θ))‖ ≤ 100 * (4 : ℝ) ^ k / t := by
  set q := Complex.exp (-(t : ℂ) + Complex.I * θ)
  have hnorm : ‖q‖ = Real.exp (-t) := by unfold q; rw [Complex.norm_exp]; simp
  have hq : ‖q‖ < 1 := by rw [hnorm]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have h1q : t / 2 ≤ 1 - ‖q‖ := by rw [hnorm]; exact one_sub_exp_neg_ge_half ht0 ht1
  have hden : t / 2 ≤ ‖1 - q‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) q
    rw [norm_one] at htri
    linarith
  have hRk := norm_RH_cplx_exp_le k ht0 ht1 θ
  have hRk1 := norm_RH_cplx_exp_le (k + 1) ht0 ht1 θ
  have hDa_norm : ‖DaC k‖ ≤ 1 := by
    unfold DaC
    rw [norm_div, norm_neg, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
    have h1 : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
      have : (k : ℂ) + 1 = ((k + 1 : Nat) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]; push_cast; rfl
    rw [h1]
    have hk6R : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
    exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  have hDe_norm : ‖DeC k‖ ≤ 1 := by
    unfold DeC
    calc ‖(1 / 2 : ℂ) - DaC k / 2‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖DaC k / 2‖ := norm_sub_le _ _
      _ = 1 / 2 + ‖DaC k‖ / 2 := by rw [norm_div, norm_one, Complex.norm_ofNat, norm_div, Complex.norm_ofNat]
      _ ≤ 1 := by linarith
  have hDf_norm : ‖DfC k‖ ≤ (k : ℝ) := by
    unfold DfC
    have hk6R : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
    calc ‖-(k : ℂ) / 4 - 1 / 12 - DaC k / 12‖
        ≤ ‖-(k : ℂ) / 4‖ + ‖(1 / 12 : ℂ)‖ + ‖DaC k / 12‖ :=
          (norm_sub_le _ _).trans (by linarith [norm_sub_le (-(k : ℂ) / 4) (1 / 12 : ℂ)])
      _ = (k : ℝ) / 4 + 1 / 12 + ‖DaC k‖ / 12 := by
          rw [norm_div, norm_neg, Complex.norm_natCast, Complex.norm_ofNat,
            norm_div, norm_one, Complex.norm_ofNat, norm_div, Complex.norm_ofNat]
      _ ≤ (k : ℝ) := by linarith
  have h1q_le : ‖1 - q‖ ≤ 2 := by
    calc ‖1 - q‖ ≤ ‖(1 : ℂ)‖ + ‖q‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have h1 : ‖DaC k / (1 - q)‖ ≤ 2 / t := by
    rw [norm_div]
    calc ‖DaC k‖ / ‖1 - q‖ ≤ 1 / (t / 2) := div_le_div₀ (by norm_num) hDa_norm (by positivity) hden
      _ = 2 / t := by ring
  have h2 : ‖DeC k‖ ≤ 1 / t := by
    have : 1 ≤ 1 / t := by rw [le_div_iff₀ ht0]; linarith
    linarith
  have h3 : ‖DfC k * (1 - q)‖ ≤ 2 * (k : ℝ) / t := by
    rw [norm_mul]
    have h4 : ‖DfC k‖ * ‖1 - q‖ ≤ 2 * (k : ℝ) := by
      calc ‖DfC k‖ * ‖1 - q‖ ≤ (k : ℝ) * 2 := mul_le_mul hDf_norm h1q_le (norm_nonneg _) (by positivity)
        _ = 2 * (k : ℝ) := by ring
    have h5 : 2 * (k : ℝ) ≤ 2 * (k : ℝ) / t := by
      rw [le_div_iff₀ ht0]; nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
    linarith
  have hk_le_4k : (k : ℝ) ≤ (4 : ℝ) ^ k := by
    have hnat : k ≤ 4 ^ k := (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (by omega) k)
    exact_mod_cast hnat
  have h1_le_4k : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  unfold deltaK
  have htri1 := norm_sub_le (RH_cplx k q - RH_cplx (k + 1) q) (DaC k / (1 - q) + DeC k + DfC k * (1 - q))
  have htri2 := norm_sub_le (RH_cplx k q) (RH_cplx (k + 1) q)
  have htri3 := norm_add_le (DaC k / (1 - q) + DeC k) (DfC k * (1 - q))
  have htri4 := norm_add_le (DaC k / (1 - q)) (DeC k)
  have h4k1 : (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := by rw [pow_succ]; ring
  rw [h4k1] at hRk1
  have hdiv_mono : (2 + 1 + 2 * (k : ℝ)) / t ≤ 5 * (4 : ℝ) ^ k / t := by
    apply div_le_div_of_nonneg_right _ (le_of_lt ht0)
    linarith
  have h40 : 8 * (4 : ℝ) ^ k / t + 8 * (4 * (4 : ℝ) ^ k) / t = 40 * ((4 : ℝ) ^ k / t) := by ring
  have h5eq : 5 * (4 : ℝ) ^ k / t = 5 * ((4 : ℝ) ^ k / t) := by ring
  have h100eq : 100 * (4 : ℝ) ^ k / t = 100 * ((4 : ℝ) ^ k / t) := by ring
  have hsum : 2 / t + 1 / t + 2 * (k : ℝ) / t = (2 + 1 + 2 * (k : ℝ)) / t := by ring
  have hpos4 : 0 ≤ (4 : ℝ) ^ k / t := by positivity
  change ‖RH_cplx k q‖ ≤ 8 * (4 : ℝ) ^ k / t at hRk
  change ‖RH_cplx (k + 1) q‖ ≤ 8 * (4 * (4 : ℝ) ^ k) / t at hRk1
  linarith only [htri1, htri2, htri3, htri4, hRk, hRk1, h1, h2, h3, hdiv_mono, h40, h5eq, h100eq, hsum, hpos4]

end OddPartHooksQuZangConjectureFails.CompCAsympRatio


