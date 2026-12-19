/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.SpecDefsConv
public import OddPartHooksQuZangConjectureFails.CompCConv

/-!
# Frozen `Spec` exports for the majorant convolution of Theorem `thm:compC-finite`
(`SpecExportConv`)

Exports under `OddPartHooksQuZangConjectureFails.Spec`, statement for statement, the step from
coefficientwise nonnegativity of the certified series `G = T V_k` to the majorant hypothesis
`2k(k + 1) D(k, n) ≤ C q(n) − Q_1(n)` of `compC_tail_neg`, delegating to the pure-kernel proofs
in `CompCConv.lean`.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.Spec

/-- The marked-row identity `b(H, n) = Σ_{i ≤ n} q(i) R_H(n − i)` (Equation `eq:marked-row`),
for every `H ≥ 1`. -/
theorem b_eq_conv_ratio (H n : Nat) (hH : 1 ≤ H) :
    (b H n : Int) = conv (fun m => (qodd m : Int)) (ratio H) n := by
  exact OddPartHooksQuZangConjectureFails.CompCConv.b_eq_conv_ratio H n hH

/-- `P = (P/T) T`: `q(n) = Σ_{i ≤ n} q_{≥11}(i) [x^{n−i}] T(x)`, where `q_{≥11}` counts the
partitions into odd parts at least `11`. -/
theorem qodd_eq_conv_qBig (n : Nat) :
    (qodd n : Int) = conv (fun m => (qBig m : Int)) tFive n := by
  exact OddPartHooksQuZangConjectureFails.CompCConv.qodd_eq_conv_qBig n

/-- The convolution `(P/T) G = P V_k` for `k ≥ 1`, coefficient by coefficient:
`Σ_{i ≤ n} q_{≥11}(i) G(n − i) = C q(n) − Q_1(n) − 2k(k + 1) D(k, n)`. -/
theorem conv_qBig_Gmaj (k C n : Nat) (hk : 1 ≤ k) :
    conv (fun m => (qBig m : Int)) (Gmaj k C) n =
      (C : Int) * (qodd n : Int) - (Qsum n : Int) -
        2 * (k : Int) * ((k : Int) + 1) * ((b k n : Int) - (b (k + 1) n : Int)) := by
  exact OddPartHooksQuZangConjectureFails.CompCConv.conv_qBig_Gmaj k C n hk

/-- The majorant `2k(k + 1) D(k, n) ≤ C q(n) − Q_1(n)` for `k ≥ 1`, from nonnegativity of the
certified series `G = T V_k` at every `m ≤ n`. -/
theorem compC_maj_of_Gmaj (k C n : Nat) (hk : 1 ≤ k) (hG : ∀ m : Nat, m ≤ n → 0 ≤ Gmaj k C m) :
    2 * (k : Int) * ((k : Int) + 1) * ((b k n : Int) - (b (k + 1) n : Int)) ≤
      (C : Int) * (qodd n : Int) - (Qsum n : Int) := by
  exact OddPartHooksQuZangConjectureFails.CompCConv.compC_maj_of_Gmaj k C n hk hG

end OddPartHooksQuZangConjectureFails.Spec
