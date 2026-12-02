/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.SpecDefs
public import OddPartHooksQuZangConjectureFails.CompDEndpoints

/-!
# Frozen `Spec` exports for the unconditional Near-Band Parity Law (`SpecExportCompD`)

Exports the four unconditional `thm:compD` theorems of `Challenge.lean` under
`OddPartHooksQuZangConjectureFails.Spec`, delegating to the pure-kernel proofs in
`CompDEndpoints.lean`.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace OddPartHooksQuZangConjectureFails.Spec

/-- Every endpoint sign of Theorem `thm:compD` holds unconditionally in the kernel. -/
theorem compD_endpoint (c : Nat) : CompDEndpointAt c :=
  CompDEndpoints.compD_endpoint c

/-- **Unconditional Near-Band Parity Law (Theorem `thm:compD`).**
For every even `k ≥ 20` and `1 ≤ c ≤ k`, `b(k, k + c) < b(k + 1, k + c)` if and only if `c` is odd. -/
theorem compD (k c : Nat) (he : k % 2 = 0) (hk : 20 ≤ k) (hc : 1 ≤ c) (hck : c ≤ k) :
    b k (k + c) < b (k + 1) (k + c) ↔ c % 2 = 1 :=
  CompDEndpoints.compD k c he hk hc hck

/-- **Unconditional Even-Complement Dominance (Theorem `thm:compD`).**
For every even `k` and even `2 ≤ c ≤ k`, `b(k + 1, k + c) ≤ b(k, k + c)`. -/
theorem compD_even (k c : Nat) (he : k % 2 = 0) (hc : c % 2 = 0) (hc2 : 2 ≤ c) (hck : c ≤ k) :
    b (k + 1) (k + c) ≤ b k (k + c) :=
  CompDEndpoints.compD_even k c he hc hc2 hck

/-- **Unconditional Diagonal Failure (Theorem `thm:compD`).**
For every `m ≥ 9` (`k = 2m + 2 ≥ 20`), `b(2m + 2, 4m + 3) < b(2m + 3, 4m + 3)`. -/
theorem compD_diag (m : Nat) (hm : 9 ≤ m) :
    b (2 * m + 2) (4 * m + 3) < b (2 * m + 3) (4 * m + 3) :=
  CompDEndpoints.compD_diag m hm

end OddPartHooksQuZangConjectureFails.Spec
