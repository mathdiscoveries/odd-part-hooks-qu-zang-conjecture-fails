/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.CompCAsympSaddle
public import OddPartHooksQuZangConjectureFails.CompCAsympRoot
public import OddPartHooksQuZangConjectureFails.CompCConv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Unconditional pure-kernel proof of Theorem `thm:compC-asymp` (`CompCAsympMain`)

Combines:
1. the exact marked-row convolution identity `CompCConv.b_eq_conv_ratio`,
2. the uniform saddle-point asymptotics for `Q_1(n) / q(n)`, `(q(n) - q(n - 1)) / q(n)`,
   and `Err_k(n) / q(n)` (`CompCAsympSaddle`), and
3. the root-localization and threshold-transfer theorem (`CompCAsympRoot`),

to prove `compC_asymp` unconditionally in pure-kernel Lean 4 with zero external hypotheses.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace OddPartHooksQuZangConjectureFails.CompCAsympMain

open OddPartHooksQuZangConjectureFails
open OddPartHooksQuZangConjectureFails.CompCAsympRatio
open OddPartHooksQuZangConjectureFails.CompCAsympGF
open OddPartHooksQuZangConjectureFails.CompCAsympSaddle

set_option maxHeartbeats 600000 in
/-- Uniform transfer estimate: there are `k1 ≥ 5` and `CE > 0` with
`|2 (b(k, n) - b(k + 1, n)) / q(n) - F_k(y_n)| ≤ CE / k^3` for every odd `k ≥ k1` and every `n`
with `y_n = crossingY k n ≥ 1 / 2`. The proof takes `k1 = 10^30` and `CE = 10^23`. -/
theorem compC_transfer_uniform :
    ∃ (k1 : Nat) (CE : ℝ), 5 ≤ k1 ∧ 0 < CE ∧
      ∀ (k : Nat), k % 2 = 1 → k1 ≤ k →
        ∀ (n : Nat), (1 / 2 : ℝ) ≤ Spec.crossingY k n →
          |2 * (((Spec.b k n : ℝ) - (Spec.b (k + 1) n : ℝ)) / (Spec.qodd n : ℝ)) -
            Spec.FkReal k (Spec.crossingY k n)| ≤ CE / (k : ℝ) ^ 3 := by
  refine ⟨10 ^ 30, (10 : ℝ) ^ 23, by omega, by positivity, ?_⟩
  intro k hodd hk n hyh
  have hkR : (10 : ℝ) ^ 30 ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_big : (1000000 : ℝ) ≤ (k : ℝ) := le_trans (by norm_num) hkR
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1 : 1 ≤ k := by omega
  set y : ℝ := Spec.crossingY k n
  have hy_pos : 0 < y := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle
    push Not at hle
    have hn0 : n = 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rfl
      · exfalso; have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hpos
        linarith
    have hy0 : y = 0 := by
      dsimp only [y]; unfold Spec.crossingY
      rw [hn0]; simp
    linarith
  -- Saddle parameter t = √(A0 / n) and eighth root s = √(√(√t))
  set t : ℝ := Real.sqrt (A0 / (n : ℝ))
  have ht0 : 0 < t := Real.sqrt_pos.mpr (div_pos A0_pos hn_pos)
  set s : ℝ := Real.sqrt (Real.sqrt (Real.sqrt t))
  have hs0 : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ht0))
  have hs8_eq : s ^ 8 = t := by
    have h1 : s ^ 2 = Real.sqrt (Real.sqrt t) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : (s ^ 2) ^ 2 = Real.sqrt t := by rw [h1, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have h3 : ((s ^ 2) ^ 2) ^ 2 = t := by rw [h2, Real.sq_sqrt (le_of_lt ht0)]
    calc s ^ 8 = ((s ^ 2) ^ 2) ^ 2 := by ring
      _ = t := h3
  have hn_eq : (n : ℝ) = A0 / (s ^ 8) ^ 2 := by
    rw [hs8_eq]
    have htsq : t ^ 2 = A0 / (n : ℝ) := Real.sq_sqrt (le_of_lt (div_pos A0_pos hn_pos))
    have hA0 : 0 < A0 := A0_pos
    rw [htsq]; field_simp <;> ring
  -- Exact identity t = 1 / (k * (k + 1) * y)
  have ht_eq_y : t = 1 / ((k : ℝ) * ((k : ℝ) + 1) * y) := by
    have h12 : 12 * (n : ℝ) / Real.pi ^ 2 = (A0 / (n : ℝ))⁻¹ := by
      unfold A0; field_simp <;> ring
    have hy_eq : y = t⁻¹ / ((k : ℝ) * ((k : ℝ) + 1)) := by
      dsimp only [y]; unfold Spec.crossingY
      rw [h12, Real.sqrt_inv]
    rw [hy_eq]; field_simp <;> ring
  have ht_le : s ^ 8 ≤ 2 / (k : ℝ) ^ 2 := by
    rw [hs8_eq, ht_eq_y, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (k : ℝ) ^ 2 ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
    have hK : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) := by positivity
    nlinarith [h1, hK, hyh]
  have hs : s ≤ 1 / 10000000 := by
    by_contra hlt
    push Not at hlt
    have h1 : (1 / 10000000 : ℝ) ^ 8 < s ^ 8 := pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    have hk2 : ((10 : ℝ) ^ 30) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hkR 2
    have h2 : 2 / (k : ℝ) ^ 2 ≤ 2 / ((10 : ℝ) ^ 30) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hk2
    have h3 : 2 / ((10 : ℝ) ^ 30) ^ 2 < (1 / 10000000 : ℝ) ^ 8 := by norm_num
    linarith
  have hq_pos : (0 : ℝ) < (Spec.qodd n : ℝ) := by exact_mod_cast CompCAsympGF.qodd_pos n
  -- Real Laurent coefficients matching DaC, DeC, DfC
  set Da : ℝ := -1 / (2 * ((k : ℝ) * ((k : ℝ) + 1)))
  set De : ℝ := 1 / 2 - Da / 2
  set Df : ℝ := -(k : ℝ) / 4 - 1 / 12 - Da / 12
  have hDaC : DaC k = (Da : ℂ) := by unfold DaC Da; push_cast; ring
  have hDeC : DeC k = (De : ℂ) := by unfold DeC De; rw [hDaC]; push_cast; ring
  have hDfC : DfC k = (Df : ℂ) := by unfold DfC Df; rw [hDaC]; push_cast; ring
  -- 1. Uniform Laurent remainder bound from errK_div_qodd_bound
  have herr_raw := errK_div_qodd_bound hodd hk hs0 hn_eq ht_le
    (CompCConv.b_eq_conv_ratio k n hk1) (CompCConv.b_eq_conv_ratio (k + 1) n (by omega))
  have herr_R : |((Spec.b k n : ℝ) - (Spec.b (k + 1) n : ℝ)) / (Spec.qodd n : ℝ) -
      (Da * ((Spec.Qsum n : ℝ) / (Spec.qodd n : ℝ)) + De +
        Df * (((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ)) / (Spec.qodd n : ℝ)))| ≤
      (10 : ℝ) ^ 22 / (k : ℝ) ^ 3 := by
    have heq_norm :
        ‖(((Spec.b k n : ℂ) - (Spec.b (k + 1) n : ℂ)) -
          (DaC k * (Spec.Qsum n : ℂ) + DeC k * (Spec.qodd n : ℂ) +
            DfC k * ((Spec.qodd n : ℂ) - (Spec.qodd (n - 1) : ℂ))))‖ / (Spec.qodd n : ℝ) =
        |((Spec.b k n : ℝ) - (Spec.b (k + 1) n : ℝ)) / (Spec.qodd n : ℝ) -
          (Da * ((Spec.Qsum n : ℝ) / (Spec.qodd n : ℝ)) + De +
            Df * (((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ)) / (Spec.qodd n : ℝ)))| := by
      rw [hDaC, hDeC, hDfC]
      have hcast :
          (((Spec.b k n : ℂ) - (Spec.b (k + 1) n : ℂ)) -
            ((Da : ℂ) * (Spec.Qsum n : ℂ) + (De : ℂ) * (Spec.qodd n : ℂ) +
              (Df : ℂ) * ((Spec.qodd n : ℂ) - (Spec.qodd (n - 1) : ℂ)))) =
          ((((Spec.b k n : ℝ) - (Spec.b (k + 1) n : ℝ)) -
            (Da * (Spec.Qsum n : ℝ) + De * (Spec.qodd n : ℝ) +
              Df * ((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ))) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      have hdiv_abs :
          |((Spec.b k n : ℝ) - (Spec.b (k + 1) n : ℝ)) -
            (Da * (Spec.Qsum n : ℝ) + De * (Spec.qodd n : ℝ) +
              Df * ((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ)))| / (Spec.qodd n : ℝ) =
          |(((Spec.b k n : ℝ) - (Spec.b (k + 1) n : ℝ)) -
            (Da * (Spec.Qsum n : ℝ) + De * (Spec.qodd n : ℝ) +
              Df * ((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ)))) / (Spec.qodd n : ℝ)| := by
        rw [abs_div, abs_of_pos hq_pos]
      rw [hdiv_abs]
      congr 1; field_simp <;> ring
    rw [← heq_norm]
    exact herr_raw
  -- 2. Q_1(n) / q(n) substitution error
  have hQ_asymp := Qsum_ratio_asymp hs0 hs hn_eq
  dsimp only at hQ_asymp
  rw [hs8_eq] at hQ_asymp
  have hs4_le : s ^ 4 ≤ 2 / (k : ℝ) := by
    have hsq : (s ^ 4) ^ 2 ≤ (2 / (k : ℝ)) ^ 2 := by
      have h1 : (s ^ 4) ^ 2 = s ^ 8 := by ring
      rw [h1]
      calc s ^ 8 ≤ 2 / (k : ℝ) ^ 2 := ht_le
        _ ≤ 4 / (k : ℝ) ^ 2 := by apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
        _ = (2 / (k : ℝ)) ^ 2 := by field_simp <;> ring
    nlinarith [pow_nonneg (le_of_lt hs0) 4, show 0 ≤ 2 / (k : ℝ) by positivity]
  have hDa_abs : |Da| ≤ 1 / (2 * (k : ℝ) ^ 2) := by
    unfold Da
    rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hQ_err : |Da * ((Spec.Qsum n : ℝ) / (Spec.qodd n : ℝ) - (1 / t + 1 / 2 + 3 / Real.pi ^ 2))| ≤
      1000000 / (k : ℝ) ^ 3 := by
    rw [abs_mul]
    calc |Da| * |(Spec.Qsum n : ℝ) / (Spec.qodd n : ℝ) - (1 / t + 1 / 2 + 3 / Real.pi ^ 2)|
        ≤ (1 / (2 * (k : ℝ) ^ 2)) * (1000000 * s ^ 4) :=
          mul_le_mul hDa_abs hQ_asymp (abs_nonneg _) (by positivity)
      _ ≤ (1 / (2 * (k : ℝ) ^ 2)) * (1000000 * (2 / (k : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1000000 / (k : ℝ) ^ 3 := by field_simp <;> ring
  -- 3. (q(n) - q(n - 1)) / q(n) substitution error
  have hD_asymp := qdiff_ratio_asymp hs0 hs hn_eq
  dsimp only at hD_asymp
  rw [hs8_eq] at hD_asymp
  have hDf_abs : |Df| ≤ (k : ℝ) := by
    unfold Df
    have hDa_le1 : |Da| ≤ 1 := by
      calc |Da| ≤ 1 / (2 * (k : ℝ) ^ 2) := hDa_abs
        _ ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have ⟨hDa_lo, hDa_hi⟩ := abs_le.mp hDa_le1
    rw [abs_le]; constructor <;> linarith
  have ht2_le : t ^ 2 ≤ 4 / (k : ℝ) ^ 4 := by
    have h := pow_le_pow_left₀ (le_of_lt ht0) (hs8_eq ▸ ht_le) 2
    calc t ^ 2 ≤ (2 / (k : ℝ) ^ 2) ^ 2 := h
      _ = 4 / (k : ℝ) ^ 4 := by field_simp <;> ring
  have hD_err : |Df * (((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ)) / (Spec.qodd n : ℝ) - t)| ≤
      4000000 / (k : ℝ) ^ 3 := by
    rw [abs_mul]
    calc |Df| * |((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ)) / (Spec.qodd n : ℝ) - t|
        ≤ (k : ℝ) * (1000000 * t ^ 2) := mul_le_mul hDf_abs hD_asymp (abs_nonneg _) (le_of_lt hkpos)
      _ ≤ (k : ℝ) * (1000000 * (4 / (k : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hkpos)
      _ = 4000000 / (k : ℝ) ^ 3 := by field_simp <;> ring
  -- 4. Exact algebraic identity: 2 * (Da * (1/t + 1/2 + 3/π²) + De + Df * t) is
  -- FkReal k y + 1/(12 K² y), where K = k (k + 1)
  have hmain_ident :
      2 * (Da * (1 / t + 1 / 2 + 3 / Real.pi ^ 2) + De + Df * t) - Spec.FkReal k y =
        1 / (12 * ((k : ℝ) * ((k : ℝ) + 1)) ^ 2 * y) := by
    unfold De Df Da Spec.FkReal
    rw [ht_eq_y]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkpos
    have hk10 : (k : ℝ) + 1 ≠ 0 := by linarith only [hkpos]
    have hy0 : y ≠ 0 := ne_of_gt hy_pos
    field_simp <;> ring
  have hmain_err : |2 * (Da * (1 / t + 1 / 2 + 3 / Real.pi ^ 2) + De + Df * t) - Spec.FkReal k y| ≤
      1 / (k : ℝ) ^ 3 := by
    rw [hmain_ident, abs_of_pos (by positivity)]
    apply one_div_le_one_div_of_le (by positivity)
    have hK2 : (k : ℝ) ^ 4 ≤ ((k : ℝ) * ((k : ℝ) + 1)) ^ 2 := by
      have h1 : (k : ℝ) ^ 2 ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith only [hkpos]
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rwa [show ((k : ℝ) ^ 2) ^ 2 = (k : ℝ) ^ 4 by ring] at h2
    have h12y : (6 : ℝ) ≤ 12 * y := by linarith only [hyh]
    have h6k4 : (k : ℝ) ^ 3 ≤ 6 * (k : ℝ) ^ 4 := by
      have hk1' : (1 : ℝ) ≤ 6 * (k : ℝ) := by linarith only [hk_big]
      calc (k : ℝ) ^ 3 = (k : ℝ) ^ 3 * 1 := (mul_one _).symm
        _ ≤ (k : ℝ) ^ 3 * (6 * (k : ℝ)) := mul_le_mul_of_nonneg_left hk1' (by positivity)
        _ = 6 * (k : ℝ) ^ 4 := by ring
    have hprod : 6 * (k : ℝ) ^ 4 ≤ (12 * y) * ((k : ℝ) * ((k : ℝ) + 1)) ^ 2 :=
      mul_le_mul h12y hK2 (by positivity) (by positivity)
    calc (k : ℝ) ^ 3 ≤ 6 * (k : ℝ) ^ 4 := h6k4
      _ ≤ (12 * y) * ((k : ℝ) * ((k : ℝ) + 1)) ^ 2 := hprod
      _ = 12 * ((k : ℝ) * ((k : ℝ) + 1)) ^ 2 * y := by ring
  -- 5. Combine all four errors by triangle inequality
  have hdecomp :
      2 * (((Spec.b k n : ℝ) - (Spec.b (k + 1) n : ℝ)) / (Spec.qodd n : ℝ)) - Spec.FkReal k y =
        2 * (((Spec.b k n : ℝ) - (Spec.b (k + 1) n : ℝ)) / (Spec.qodd n : ℝ) -
          (Da * ((Spec.Qsum n : ℝ) / (Spec.qodd n : ℝ)) + De +
            Df * (((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ)) / (Spec.qodd n : ℝ)))) +
        2 * (Da * ((Spec.Qsum n : ℝ) / (Spec.qodd n : ℝ) - (1 / t + 1 / 2 + 3 / Real.pi ^ 2))) +
        2 * (Df * (((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ)) / (Spec.qodd n : ℝ) - t)) +
        (2 * (Da * (1 / t + 1 / 2 + 3 / Real.pi ^ 2) + De + Df * t) - Spec.FkReal k y) := by
    ring
  rw [hdecomp]
  have s1 := abs_add_le
    (2 * (((Spec.b k n : ℝ) - (Spec.b (k + 1) n : ℝ)) / (Spec.qodd n : ℝ) -
      (Da * ((Spec.Qsum n : ℝ) / (Spec.qodd n : ℝ)) + De +
        Df * (((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ)) / (Spec.qodd n : ℝ)))) +
      2 * (Da * ((Spec.Qsum n : ℝ) / (Spec.qodd n : ℝ) - (1 / t + 1 / 2 + 3 / Real.pi ^ 2))) +
      2 * (Df * (((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ)) / (Spec.qodd n : ℝ) - t)))
    (2 * (Da * (1 / t + 1 / 2 + 3 / Real.pi ^ 2) + De + Df * t) - Spec.FkReal k y)
  have s2 := abs_add_le
    (2 * (((Spec.b k n : ℝ) - (Spec.b (k + 1) n : ℝ)) / (Spec.qodd n : ℝ) -
      (Da * ((Spec.Qsum n : ℝ) / (Spec.qodd n : ℝ)) + De +
        Df * (((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ)) / (Spec.qodd n : ℝ)))) +
      2 * (Da * ((Spec.Qsum n : ℝ) / (Spec.qodd n : ℝ) - (1 / t + 1 / 2 + 3 / Real.pi ^ 2))))
    (2 * (Df * (((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ)) / (Spec.qodd n : ℝ) - t)))
  have s3 := abs_add_le
    (2 * (((Spec.b k n : ℝ) - (Spec.b (k + 1) n : ℝ)) / (Spec.qodd n : ℝ) -
      (Da * ((Spec.Qsum n : ℝ) / (Spec.qodd n : ℝ)) + De +
        Df * (((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ)) / (Spec.qodd n : ℝ)))))
    (2 * (Da * ((Spec.Qsum n : ℝ) / (Spec.qodd n : ℝ) - (1 / t + 1 / 2 + 3 / Real.pi ^ 2))))
  have h2a : |2 * (((Spec.b k n : ℝ) - (Spec.b (k + 1) n : ℝ)) / (Spec.qodd n : ℝ) -
      (Da * ((Spec.Qsum n : ℝ) / (Spec.qodd n : ℝ)) + De +
        Df * (((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ)) / (Spec.qodd n : ℝ))))| ≤
      2 * ((10 : ℝ) ^ 22 / (k : ℝ) ^ 3) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [herr_R]
  have h2b : |2 * (Da * ((Spec.Qsum n : ℝ) / (Spec.qodd n : ℝ) - (1 / t + 1 / 2 + 3 / Real.pi ^ 2)))| ≤
      2 * (1000000 / (k : ℝ) ^ 3) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hQ_err]
  have h2c : |2 * (Df * (((Spec.qodd n : ℝ) - (Spec.qodd (n - 1) : ℝ)) / (Spec.qodd n : ℝ) - t))| ≤
      2 * (4000000 / (k : ℝ) ^ 3) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hD_err]
  have hsum_le :
      2 * ((10 : ℝ) ^ 22 / (k : ℝ) ^ 3) + 2 * (1000000 / (k : ℝ) ^ 3) +
      2 * (4000000 / (k : ℝ) ^ 3) + 1 / (k : ℝ) ^ 3 ≤ (10 : ℝ) ^ 23 / (k : ℝ) ^ 3 := by
    have heq : 2 * ((10 : ℝ) ^ 22 / (k : ℝ) ^ 3) + 2 * (1000000 / (k : ℝ) ^ 3) +
        2 * (4000000 / (k : ℝ) ^ 3) + 1 / (k : ℝ) ^ 3 =
        (2 * (10 : ℝ) ^ 22 + 2 * 1000000 + 2 * 4000000 + 1) / (k : ℝ) ^ 3 := by ring
    rw [heq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    norm_num
  linarith only [s1, s2, s3, h2a, h2b, h2c, hmain_err, hsum_le]

/-- **Theorem `thm:compC-asymp` (Uniform Odd-`k` Crossing Asymptotic)**: unconditional pure-kernel
proof via saddle-point analysis of `R_k(q) - R_{k+1}(q)` and the root-localization transfer. -/
theorem compC_asymp :
    ∃ (k0 : Nat) (C_W C_N : ℝ), 5 ≤ k0 ∧ 0 < C_W ∧ 0 < C_N ∧
      ∀ (k : Nat), k % 2 = 1 → k0 ≤ k →
        ∃ (y0 : ℝ),
          ((1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ 1 ∧ Spec.FkReal k y0 = 0 ∧
            ∀ y : ℝ, (1 / 2 : ℝ) ≤ y → Spec.FkReal k y = 0 → y = y0) ∧
          (∀ n : Nat, (1 / 2 : ℝ) ≤ Spec.crossingY k n →
            Spec.crossingY k n < y0 - C_W / (k : ℝ) ^ 3 → Spec.b (k + 1) n < Spec.b k n) ∧
          (∀ n : Nat, y0 + C_W / (k : ℝ) ^ 3 < Spec.crossingY k n →
            Spec.b k n < Spec.b (k + 1) n) ∧
          ∃ (Nstar : Nat),
            1 ≤ Nstar ∧
            Spec.b (k + 1) (Nstar - 1) ≤ Spec.b k (Nstar - 1) ∧
            (∀ n : Nat, Nstar ≤ n → Spec.b k n < Spec.b (k + 1) n) ∧
            Spec.crossingY k (Nstar - 1) ≤ y0 + C_W / (k : ℝ) ^ 3 ∧
            y0 - C_W / (k : ℝ) ^ 3 ≤ Spec.crossingY k Nstar ∧
            |(Nstar : ℝ) / ((Real.pi ^ 2 / 12) * (k : ℝ) ^ 3 * ((k : ℝ) + 1)) -
              (1 - (7 / 12 + 6 / Real.pi ^ 2) / (k : ℝ) ^ 2)| ≤ C_N / (k : ℝ) ^ 3 :=
  CompCAsympRoot.compC_asymp_of_transfer CompCAsympGF.qodd_pos compC_transfer_uniform

end OddPartHooksQuZangConjectureFails.CompCAsympMain
