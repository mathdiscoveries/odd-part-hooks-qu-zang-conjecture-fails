/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.SpecDefsRec

/-!
# Zero-import frozen `Spec` definitions, round 3: the majorant convolution and the grid (`SpecDefsConv`)

Pure-`Init` mirror of the round 3 definitions in `Challenge.lean` for Theorems
`thm:compC-finite` and `thm:compC-asymp`: the marked-row ratio `R_H = B_H/P` of Equation
`eq:marked-row` as an explicit coefficient function, the majorant series `V_k` and `G = T V_k`
of the step-`315` certificate, and the two sides of the even-grid collapse identity.

Generated and checked by AI systems.
-/

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.Spec

/-! ## Round 3 companion definitions: the marked-row ratio and the majorant convolution -/

/-- `boxGen h d n`: the weakly decreasing lists of length `h` with entries in `{0, …, d}` and
sum `n` (partitions of `n` in an `h × d` box). -/
def boxGen : Nat → Nat → Nat → List (List Nat)
  | 0, _, n => if n = 0 then [[]] else []
  | h + 1, d, n =>
    ((List.range (d + 1)).filter (fun a => decide (a ≤ n))).flatMap
      (fun a => (boxGen h a (n - a)).map (a :: ·))

/-- The Gaussian binomial `G_{h,d}(x) = [h + d choose d]_x`, coefficient by coefficient. -/
def boxCount (h d n : Nat) : Int := ((boxGen h d n).length : Int)

/-- The `(A, r)` numerator of `R_H` in Equation `eq:marked-row`: with `d = ⌊A/2⌋`,
`h = H − 1 − A`, `E = h + 1 + r` and `m_0 = 1` (`A` even) or `3` (`A` odd), the coefficient of
`x^n` in `(−1)^r x^{2d + r(r−1) + m_0 E} G_{h,d}(x²) G_{r,d−r}(x²)`. -/
def ratioNum (H A r n : Nat) : Int :=
  if 2 * (A / 2) + r * (r - 1) + (if A % 2 = 0 then 1 else 3) * (H - 1 - A + 1 + r) ≤ n ∧
      (n - (2 * (A / 2) + r * (r - 1) + (if A % 2 = 0 then 1 else 3) * (H - 1 - A + 1 + r))) % 2 = 0
  then
    (if r % 2 = 0 then 1 else -1) *
      conv (boxCount (H - 1 - A) (A / 2)) (boxCount r (A / 2 - r))
        ((n - (2 * (A / 2) + r * (r - 1) + (if A % 2 = 0 then 1 else 3) * (H - 1 - A + 1 + r))) / 2)
  else 0

/-- The marked-row ratio `R_H(x) = B_H(x)/P(x)` of Equation `eq:marked-row`, coefficient by
coefficient: `Σ_{A < H} Σ_{r ≤ ⌊A/2⌋} N_{A,r}(x)/(1 − x^{2E})` with `E = H − 1 − A + 1 + r`. -/
def ratio (H n : Nat) : Int :=
  ((List.range H).map (fun A => ((List.range (A / 2 + 1)).map (fun r =>
    divX (2 * (H - 1 - A + 1 + r)) (ratioNum H A r) n)).sum)).sum

/-- `T(x) = Π_{s ∈ {1, 3, 5, 7, 9}} (1 − x^s)^{-1}`, the factor of the majorant certificate. -/
def tFive : Nat → Int := wArr 5

/-- `[x^n] P(x)/T(x) = [x^n] Π_{s ≥ 11 odd} (1 − x^s)^{-1}`: the number of partitions of `n` into
odd parts at least `11`. -/
def qBig (n : Nat) : Nat :=
  ((allParts n).filter (fun l => l.all (fun x => x % 2 == 1 && decide (11 ≤ x)))).length

/-- `[x^n] V_k(x)` for `V_k(x) = C − (1 − x)^{-1} − 2k(k + 1)(R_k(x) − R_{k+1}(x))`. -/
def Vmaj (k C n : Nat) : Int :=
  (if n = 0 then (C : Int) else 0) - 1 -
    2 * (k : Int) * ((k : Int) + 1) * (ratio k n - ratio (k + 1) n)

/-- `[x^n] G(x)` for the certified series `G = T V_k` of the majorant certificate. -/
def Gmaj (k C n : Nat) : Int := conv tFive (Vmaj k C) n

/-! ## Round 3 companion definitions: the even-grid collapse (Theorem `thm:compC-asymp`) -/

/-- The even-grid arm sum `[Q^n] Q^d G_{l,d}(Q) Σ_{v ≥ 0} Q^{(v+1)(l+1)} (Q^{v+1}; Q)_d`. -/
def gridArm (l d n : Nat) : Int :=
  ((List.range (n + 1)).map (fun v =>
    if d + (v + 1) * (l + 1) ≤ n then
      conv (boxCount l d) (qpoch (v + 1) d) (n - d - (v + 1) * (l + 1))
    else 0)).sum

/-- The reference arm `[Q^n] Q^{h'}/(1 − Q^{h'})` with `h' = l + d + 1`. -/
def gridRef (l d n : Nat) : Int := if 1 ≤ n ∧ n % (l + d + 1) = 0 then 1 else 0

end OddPartHooksQuZangConjectureFails.Spec
