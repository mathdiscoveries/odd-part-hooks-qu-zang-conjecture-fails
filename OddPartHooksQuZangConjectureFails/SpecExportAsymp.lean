/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.SpecDefsAsymp
public import OddPartHooksQuZangConjectureFails.CompCAsymp

/-!
# Frozen `Spec` exports for Theorem `thm:compC-asymp` (`SpecExportAsymp`)

Exports the frozen Part 3 statements of `Challenge.lean` for the exact Laurent-coefficient
subtraction (Equation `eq:laurent`) and the crossing-coefficient algebra of `F_k`, statement for
statement, delegating to the pure-kernel, Mathlib-free proofs in `CompCAsymp.lean`. The field
statements are generic over a core ordered field, so they instantiate at Mathlib's `ℝ`.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace OddPartHooksQuZangConjectureFails.Spec

/-! ## The Laurent differences (Equation `eq:laurent`) -/

/-- `A_k − A_{k+1} = D_a = (−1)^k/(2k(k + 1))` for `k ≥ 1`. -/
theorem laurent_Da (k : Nat) (hk : 1 ≤ k) :
    laurentA k - laurentA (k + 1) = eqDa (if k % 2 = 0 then (1 : Rat) else -1) (k : Rat) :=
  CompCAsymp.laurent_Da k hk

/-- `e_k − e_{k+1} = D_e = 1/2 − D_a/2` for `k ≥ 1`. -/
theorem laurent_De (k : Nat) (hk : 1 ≤ k) :
    laurentE k - laurentE (k + 1) = eqDe (if k % 2 = 0 then (1 : Rat) else -1) (k : Rat) :=
  CompCAsymp.laurent_De k hk

/-- `f_k − f_{k+1} = D_f = −k/4 − (3 + (−1)^k)/24 − D_a/12` for `k ≥ 1`. -/
theorem laurent_Df (k : Nat) (hk : 1 ≤ k) :
    laurentF k - laurentF (k + 1) = eqDf (if k % 2 = 0 then (1 : Rat) else -1) (k : Rat) :=
  CompCAsymp.laurent_Df k hk

/-! ## The crossing algebra of `F_k` (Theorem `thm:compC-asymp`) -/

/-- `K y F_k(y) = −(K y² − (K − c) y + k/2 + 1/6)` with `K = k(k + 1)`, for `k > 0` and
`y ≠ 0`. -/
theorem Fk_quadratic {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
    [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α]
    (k c y : α) (hk : 0 < k) (hy : y ≠ 0) :
    k * (k + 1) * y * Fk k c y = -(k * (k + 1) * y * y - (k * (k + 1) - c) * y + (k / 2 + 1 / 6)) :=
  CompCAsymp.Fk_quad k c y hk hy

/-- `F_k(1/2) > 0` for `k ≥ 3` and `0 ≤ c ≤ 1`. -/
theorem Fk_half_pos {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
    [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α]
    (k c : α) (hk : 3 ≤ k) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : 0 < Fk k c (1 / 2) :=
  CompCAsymp.Fk_half_pos k c hk hc0 hc1

/-- `F_k` decreases with slope at most `−1/2` on `[1/2, ∞)` for `k ≥ 4`. -/
theorem Fk_slope {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
    [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α]
    (k c y y' : α) (hk : 4 ≤ k) (hy : 1 / 2 ≤ y) (hyy : y ≤ y') :
    (y' - y) / 2 ≤ Fk k c y - Fk k c y' :=
  CompCAsymp.Fk_slope k c y y' hk hy hyy

/-- The exact residual of the second-order approximation for `k ≥ 2` and `0 ≤ c ≤ 1`:
`144 k³ K y₂ F_k(y₂) = −((36 − 72c)k² + (132c − 11)k + 144c² − 24c + 1)`. -/
theorem Fk_y2 {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
    [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α]
    (k c : α) (hk : 2 ≤ k) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    144 * (k * k * k) * (k * (k + 1)) * y2 k c * Fk k c (y2 k c) =
      -((36 - 72 * c) * (k * k) + (132 * c - 11) * k + (144 * c * c - 24 * c + 1)) :=
  CompCAsymp.Fk_y2 k c hk hc0 hc1

/-- `|F_k(y₂)| ≤ 1/k³` for `k ≥ 5` and `0 ≤ c ≤ 1`. -/
theorem Fk_y2_small {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
    [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α]
    (k c : α) (hk : 5 ≤ k) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    -1 / (k * k * k) ≤ Fk k c (y2 k c) ∧ Fk k c (y2 k c) ≤ 1 / (k * k * k) :=
  CompCAsymp.Fk_y2_small k c hk hc0 hc1

/-- Every root `y ≥ 1/2` of `F_k` lies within `2/k³` of `y₂(k)` for `k ≥ 5` and `0 ≤ c ≤ 1`. -/
theorem root_near_y2 {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
    [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α]
    (k c y : α) (hk : 5 ≤ k) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hy : 1 / 2 ≤ y)
    (h0 : Fk k c y = 0) :
    y2 k c - 2 / (k * k * k) ≤ y ∧ y ≤ y2 k c + 2 / (k * k * k) :=
  CompCAsymp.root_near_y2 k c y hk hc0 hc1 hy h0

/-- For `k > 0`, `((k + 1)/k) y₂²` expanded in powers of `1/k`; its `1/k²` coefficient is
`−(7/12 + 2c)` (with `c = 3/π²`, `7/12 + 6/π²`). -/
theorem nstar_coeff {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
    [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α]
    (k c : α) (hk : 0 < k) :
    (k + 1) / k * (y2 k c * y2 k c) = 1 - (7 / 12 + 2 * c) / (k * k) + (1 / 3 - c) / (k * k * k) +
      (c * c + 5 * c / 6 - 11 / 144) / (k * k * k * k) + (c * c - c / 6 + 1 / 144) / (k * k * k * k * k) :=
  CompCAsymp.nstar_coeff k c hk

/-- The crossing identity for `k > 0` and `y ≠ 0`: with `s = −1`,
`2(D_a (K y + 1/2 + c) + D_e + D_f/(K y))` equals `F_k(y) + 1/(12 K² y)`. -/
theorem crossing_main {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α]
    [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α]
    (k c y : α) (hk : 0 < k) (hy : y ≠ 0) :
    2 * (eqDa (-1) k * (k * (k + 1) * y + 1 / 2 + c) + eqDe (-1) k + eqDf (-1) k / (k * (k + 1) * y)) =
      Fk k c y + 1 / (12 * (k * (k + 1)) * (k * (k + 1)) * y) :=
  CompCAsymp.crossing_main k c y hk hy

end OddPartHooksQuZangConjectureFails.Spec
