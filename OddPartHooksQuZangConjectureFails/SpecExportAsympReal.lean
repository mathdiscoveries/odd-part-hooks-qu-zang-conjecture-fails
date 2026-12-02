/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.SpecDefsAsympReal
public import OddPartHooksQuZangConjectureFails.CompCAsympMain

/-!
# Frozen `Spec` exports for Theorem `thm:compC-asymp` (`SpecExportAsympReal`)

Exports the unconditional real-valued root-uniqueness theorem and the full Uniform Odd-`k`
Crossing Asymptotic (`thm:compC-asymp`) of `Challenge.lean` under
`OddPartHooksQuZangConjectureFails.Spec`.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace OddPartHooksQuZangConjectureFails.Spec

/-- For every `k ≥ 5`, `FkReal k y = 0` has a unique root `y₀ ∈ [1/2, ∞)`, and `1/2 ≤ y₀ ≤ 1`. -/
theorem FkReal_unique_root (k : Nat) (hk : 5 ≤ k) :
    ∃ y0 : ℝ, (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ 1 ∧ FkReal k y0 = 0 ∧
      ∀ y : ℝ, (1 / 2 : ℝ) ≤ y → FkReal k y = 0 → y = y0 :=
  ⟨CompCAsympRoot.y0Root k, CompCAsympRoot.FkReal_unique_root k hk⟩

/-- **Theorem `thm:compC-asymp` (Uniform Odd-`k` Crossing Asymptotic)**: unconditional pure-kernel
proof via saddle-point analysis of `R_k(q) - R_{k+1}(q)` and the root-localization transfer. -/
theorem compC_asymp :
    ∃ (k0 : Nat) (C_W C_N : ℝ), 5 ≤ k0 ∧ 0 < C_W ∧ 0 < C_N ∧
      ∀ (k : Nat), k % 2 = 1 → k0 ≤ k →
        ∃ (y0 : ℝ),
          ((1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ 1 ∧ FkReal k y0 = 0 ∧
            ∀ y : ℝ, (1 / 2 : ℝ) ≤ y → FkReal k y = 0 → y = y0) ∧
          (∀ n : Nat, (1 / 2 : ℝ) ≤ crossingY k n →
            crossingY k n < y0 - C_W / (k : ℝ) ^ 3 → b (k + 1) n < b k n) ∧
          (∀ n : Nat, y0 + C_W / (k : ℝ) ^ 3 < crossingY k n →
            b k n < b (k + 1) n) ∧
          ∃ (Nstar : Nat),
            1 ≤ Nstar ∧
            b (k + 1) (Nstar - 1) ≤ b k (Nstar - 1) ∧
            (∀ n : Nat, Nstar ≤ n → b k n < b (k + 1) n) ∧
            crossingY k (Nstar - 1) ≤ y0 + C_W / (k : ℝ) ^ 3 ∧
            y0 - C_W / (k : ℝ) ^ 3 ≤ crossingY k Nstar ∧
            |(Nstar : ℝ) / ((Real.pi ^ 2 / 12) * (k : ℝ) ^ 3 * ((k : ℝ) + 1)) -
              (1 - (7 / 12 + 6 / Real.pi ^ 2) / (k : ℝ) ^ 2)| ≤ C_N / (k : ℝ) ^ 3 :=
  CompCAsympMain.compC_asymp

end OddPartHooksQuZangConjectureFails.Spec
