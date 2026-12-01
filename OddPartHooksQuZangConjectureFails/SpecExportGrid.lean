/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.SpecDefsAsymp
public import OddPartHooksQuZangConjectureFails.CompCGrid

/-!
# Frozen `Spec` exports for the finite identities of Theorem `thm:compC-asymp` (`SpecExportGrid`)

Exports the frozen statements of `Challenge.lean` for the exact finite identities of the
asymptotic proof under `OddPartHooksQuZangConjectureFails.Spec`, statement for statement,
delegating to the pure-kernel proofs in `CompCGrid.lean`: the two binomial cancellations behind
the Laurent coefficients and the even-grid collapse identity.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace OddPartHooksQuZangConjectureFails.Spec

/- With Mathlib in scope, `List.sum` would pick the `Zero` instance through
`MulZeroClass.toZero` and `r ^ j` on `Int` the `Monoid.toNPow` power, so the elaborated
statements would differ from the zero-import `Challenge.lean` ones. Locally preferring the
core instances `Zero.ofOfNat0` and `instPowNat` reproduces the `Challenge.lean` terms exactly
(checked with `pp.all` against a Mathlib-free elaboration). -/
attribute [local instance 2000] Zero.ofOfNat0 instPowNat

/-- Beta-type cancellation behind the Laurent coefficients:
`Σ_{r ≤ d} (−1)^r C(h + d, d) C(d, r)/(h + 1 + r) = 1/(h + d + 1)`. -/
theorem beta_sum (h d : Nat) :
    ((List.range (d + 1)).map (fun r => (if r % 2 = 0 then (1 : Rat) else -1) *
      ((binom (h + d) d : Nat) : Rat) * ((binom d r : Nat) : Rat) / ((h + 1 + r : Nat) : Rat))).sum =
      1 / ((h + d + 1 : Nat) : Rat) := by
  exact OddPartHooksQuZangConjectureFails.CompCGrid.beta_sum h d

/-- The `d`-th finite difference kills powers of degree below `d`:
`Σ_{r ≤ d} (−1)^r C(d, r) r^j = 0` for `j < d`. -/
theorem alt_binom_pow (d j : Nat) (hj : j < d) :
    ((List.range (d + 1)).map (fun r => (if r % 2 = 0 then (1 : Int) else -1) *
      (binom d r : Int) * (r : Int) ^ j)).sum = 0 := by
  exact OddPartHooksQuZangConjectureFails.CompCGrid.alt_binom_pow d j hj

/-- Even-grid collapse: `Q^d G_{l,d}(Q) Σ_{v ≥ 0} Q^{(v+1)(l+1)} (Q^{v+1}; Q)_d` equals
`Q^{h'}/(1 − Q^{h'})` with `h' = l + d + 1`, coefficient by coefficient. -/
theorem grid_collapse (l d n : Nat) : gridArm l d n = gridRef l d n := by
  exact OddPartHooksQuZangConjectureFails.CompCGrid.grid_collapse l d n

end OddPartHooksQuZangConjectureFails.Spec
