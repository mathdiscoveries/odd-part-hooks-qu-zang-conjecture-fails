/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.SpecDefsTail
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Frozen real-valued definitions for Theorem `thm:compC-asymp` (`SpecDefsAsympReal`)

Exact mirror of the real-valued definitions `crossingY` and `FkReal` in `Challenge.lean`
for the Uniform Odd-`k` Crossing Asymptotic (`thm:compC-asymp`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.Spec

/-- Normalized crossing coordinate `y_n = √(12 n / π²) / (k(k + 1))`. -/
noncomputable def crossingY (k n : Nat) : ℝ :=
  Real.sqrt (12 * (n : ℝ) / Real.pi ^ 2) / ((k : ℝ) * ((k : ℝ) + 1))

/-- Model function `F_k(y) = 1 − y − (k/2 + 1/6)/(k(k+1)y) − 3/(π² k(k+1))` over `ℝ`. -/
noncomputable def FkReal (k : Nat) (y : ℝ) : ℝ :=
  1 - y - ((k : ℝ) / 2 + 1 / 6) / ((k : ℝ) * ((k : ℝ) + 1) * y) -
    3 / (Real.pi ^ 2 * ((k : ℝ) * ((k : ℝ) + 1)))

end OddPartHooksQuZangConjectureFails.Spec
