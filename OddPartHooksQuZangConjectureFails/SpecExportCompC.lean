/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.SpecDefs
public import OddPartHooksQuZangConjectureFails.CompC

/-!
# Frozen `Spec` exports for Theorem `thm:compC-finite` (`SpecExportCompC`)

Exports the five frozen odd-`k` negative-set statements of `Challenge.lean` under
`OddPartHooksQuZangConjectureFails.Spec`, statement for statement, delegating to the
pure-kernel proofs in `CompC.lean` (which work directly over the `Spec` definitions, so no
bridge to the library twins is needed).

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.Spec

/-! ## Odd-`k` negative sets (`thm:compC-finite`): the exact implications -/

/-- Every `q(n)` is positive. -/
theorem qodd_pos (n : Nat) : 0 < qodd n := by
  exact OddPartHooksQuZangConjectureFails.CompC.qodd_pos n

/-- Ratio-product monotonicity: `q(m − j)/q(m) ≤ q(n − j)/q(n)` whenever `j + 32 ≤ m ≤ n` and
`q` is log-concave at every `33 ≤ r < n` (Dong and Ji prove this for every `r ≥ 33`). -/
theorem qodd_ratio_mono (j m n : Nat) (hjm : j + 32 ≤ m) (hmn : m ≤ n)
    (hLC : ∀ r : Nat, 33 ≤ r → r < n → qodd (r - 1) * qodd (r + 1) ≤ qodd r * qodd r) :
    qodd (m - j) * qodd n ≤ qodd (n - j) * qodd m := by
  exact OddPartHooksQuZangConjectureFails.CompC.qodd_ratio_mono j m n hjm hmn hLC

/-- Strict tail sign at `n ≥ M` for `k ≥ 1` and `J + 32 ≤ M`: the ratio floor
`C q(M) < Σ_{j ≤ J} q(M − j)`, log-concavity of `q` at every `33 ≤ r < n`, and the majorant
`2k(k + 1) D(k, n) ≤ C q(n) − Q_1(n)` at `n` give `D(k, n) < 0`. -/
theorem compC_tail_neg (k C M J n : Nat) (hk : 1 ≤ k) (hJM : J + 32 ≤ M) (hMn : M ≤ n)
    (hfloor : C * qodd M < qWindow M J)
    (hLC : ∀ r : Nat, 33 ≤ r → r < n → qodd (r - 1) * qodd (r + 1) ≤ qodd r * qodd r)
    (hmaj : 2 * (k : Int) * ((k : Int) + 1) * ((b k n : Int) - (b (k + 1) n : Int)) ≤
      (C : Int) * (qodd n : Int) - (Qsum n : Int)) :
    b k n < b (k + 1) n := by
  exact OddPartHooksQuZangConjectureFails.CompC.compC_tail_neg k C M J n hk hJM hMn hfloor hLC
    hmaj

/-- The negative set at `n` for `k ≥ 1`, `J + 32 ≤ M`, and `N* ≤ M`: an exact classification on
the prefix `m < M`, the ratio floor `C q(M) < Σ_{j ≤ J} q(M − j)`, log-concavity of `q` at every
`33 ≤ r < n`, and the majorant at `n` (when `n ≥ M`) place `n` in
`Neg(k) = {k + c : c odd, 1 ≤ c ≤ c°} ∪ {n ≥ N*}` exactly when `D(k, n) < 0`. -/
theorem compC_neg_set (k C M J c0 Nstar n : Nat) (hk : 1 ≤ k) (hJM : J + 32 ≤ M)
    (hNM : Nstar ≤ M) (hfloor : C * qodd M < qWindow M J)
    (hLC : ∀ r : Nat, 33 ≤ r → r < n → qodd (r - 1) * qodd (r + 1) ≤ qodd r * qodd r)
    (hmaj : M ≤ n →
      2 * (k : Int) * ((k : Int) + 1) * ((b k n : Int) - (b (k + 1) n : Int)) ≤
        (C : Int) * (qodd n : Int) - (Qsum n : Int))
    (hprefix : ∀ m : Nat, m < M →
      (b k m < b (k + 1) m ↔ ((k + 1 ≤ m ∧ m ≤ k + c0 ∧ (m - k) % 2 = 1) ∨ Nstar ≤ m))) :
    b k n < b (k + 1) n ↔ ((k + 1 ≤ n ∧ n ≤ k + c0 ∧ (n - k) % 2 = 1) ∨ Nstar ≤ n) := by
  exact OddPartHooksQuZangConjectureFails.CompC.compC_neg_set k C M J c0 Nstar n hk hJM hNM hfloor
    hLC hmaj hprefix

/-- Soundness of the step-`h` tail certificate for `1 ≤ h ≤ B`: nonnegativity of `Δ_h^r a` on
`n ≥ B`, of `Δ_h^t a` for `1 ≤ t < r` on the boundary block `B − h ≤ n < B`, and of `a` on
`n < B` give `a(n) ≥ 0` for every `n`. -/
theorem nonneg_of_bdiff_cert (a : Nat → Int) (h r B : Nat) (hh : 1 ≤ h) (hB : h ≤ B)
    (htail : ∀ n : Nat, B ≤ n → 0 ≤ bdiffIter h r a n)
    (hbdry : ∀ t : Nat, 1 ≤ t → t < r → ∀ n : Nat, B - h ≤ n → n < B → 0 ≤ bdiffIter h t a n)
    (hpre : ∀ n : Nat, n < B → 0 ≤ a n) :
    ∀ n : Nat, 0 ≤ a n := by
  exact OddPartHooksQuZangConjectureFails.CompC.nonneg_of_bdiff_cert a h r B hh hB htail hbdry hpre

end OddPartHooksQuZangConjectureFails.Spec
