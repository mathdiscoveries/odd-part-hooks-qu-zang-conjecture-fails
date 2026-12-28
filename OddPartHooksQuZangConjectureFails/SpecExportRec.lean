/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.SpecDefsRec
public import OddPartHooksQuZangConjectureFails.CompDRec

/-!
# Frozen `Spec` exports for the endpoint recurrences (`SpecExportRec`)

Exports, statement for statement, the Part 3 theorems of `Challenge.lean` for Theorem
`thm:compD`: the coefficient recurrences of `compute_img01_gmp` and `img01_eval` in the archived
checker `verify_marked_positive.c` (frozen in `SpecDefsRec`) compute the enumerative definitions
of `SpecDefs`, the Boolean endpoint check is equivalent to `CompDEndpointAt`, and the nineteen
endpoint signs `1 ≤ c ≤ 19` hold (`c = 0` is trivial). The proofs are in `CompDRec.lean`.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace OddPartHooksQuZangConjectureFails.Spec

/-- `p_arr` after the passes for the parts `1, …, m` holds `p(s)` at every `s ≤ m`. -/
theorem pArr_eq (m s : Nat) (hs : s ≤ m) : pArr m s = (pcount s : Int) :=
  CompDRec.pArr_eq_pcount m s hs

/-- `alt_arr(s) = Σ_{ν ⊢ s} (−1)^{ℓ(ν)} = p(s) − 2(T(s) − 2F(s))`. -/
theorem altArr_eq (s : Nat) :
    altArr s s = (pcount s : Int) - 2 * ((Tcount s : Int) - 2 * (Fcount s : Int)) :=
  CompDRec.altArr_eq_count s

/-- `O(s) = T(s) − 2F(s)`, the number of partitions of `s` with an odd number of parts. -/
theorem oArr_eq (s : Nat) : oArr s = (Tcount s : Int) - 2 * (Fcount s : Int) :=
  CompDRec.oArr_eq_count s

/-- `L(s) = Σ_{j=1}^{s} τ(j) p(s − j) = T(s)`. -/
theorem lArr_eq (s : Nat) : lArr s = (Tcount s : Int) :=
  CompDRec.lArr_eq_count s

/-- `C_arr(c) = Σ_{2s < c} p(s) d_odd(c − 2s)` is the first-column count `C(c)`. -/
theorem cArr_eq (c : Nat) : cArr c = (Ccount c : Int) :=
  CompDRec.cArr_eq_count c

/-- `R0_arr`, `R1_arr` are the first-row counts `R_ε(c)`. -/
theorem rArr_eq (ε c : Nat) (hε : ε ≤ 1) : rArr ε c = (Rrow ε c : Int) :=
  CompDRec.rArr_eq_count ε c hε

/-- `img01_eval(H, c) = b(H, H + c)` for `H ≥ max(c, 1)`. -/
theorem img01_eq (H c : Nat) (hH : max c 1 ≤ H) : img01 H c = (b H (H + c) : Int) :=
  CompDRec.img01_eq_b H c hH

/-- The Boolean endpoint check at `c` is the endpoint sign `CompDEndpointAt c`. -/
theorem endpointCheck_iff (c : Nat) : endpointCheck c = true ↔ CompDEndpointAt c :=
  CompDRec.endpointCheck_iff_at c

/-- The endpoint signs for `c ≤ 19`, by kernel evaluation of the recurrences. -/
theorem compD_endpoint_le19 (c : Nat) (hc : c ≤ 19) : CompDEndpointAt c :=
  CompDRec.endpoint_le19 c hc

end OddPartHooksQuZangConjectureFails.Spec
