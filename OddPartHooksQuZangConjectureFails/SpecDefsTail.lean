/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.SpecDefsAsymp

/-!
# Zero-import frozen `Spec` definitions, round 4: the periodic-residue tail (`SpecDefsTail`)

Pure-`Init` mirror of the round 4 definitions in `Challenge.lean` for the step-`h` majorant
certificate of Theorem `thm:compC-finite`. For `G_u = T_u V_k` with
`T_u = Π_{t < u} (1 − x^{2t+1})^{-1}` and a period `h` divisible by `1, 3, …, 2u − 1`, the
fourfold (in general `(u − 1)`-fold) backward difference is
`Δ_h^{u−1} G_u = C B_{u,h}/(1 − x^h) + Σ_s g_s` with `g_s = B_{u,h} ρ_s/((1 − x^s)(1 − x^h))`,
where `V_k = C + Σ_s ρ_s(x)/(1 − x^s)` over the denominators `s = 1, 2, 4, …, 2(k + 1)`. These
definitions give every quantity of the finite residue checks: the residual periods
`p_s = s/gcd(s, h)`, the scale `P_h = lcm_s p_s`, the increments `δ_s(i)`, the slopes `σ_i`,
the periodic parts `φ_{s,i}` and the certified lower bound at each residue `i`. The certificate
of the paper is the case `u = 5`, `h = 315`, where `Gser 5 = Gmaj`.

None of the definitions uses pattern matching, so no equation-compiler matcher is shared with
or added to the earlier definitions.

Generated and checked by AI systems.
-/

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.Spec

/-! ## Round 4 companion definitions: the periodic-residue tail of the majorant certificate -/

/-- The certified series `G_u = T_u V_k` with `T_u = Π_{t < u} (1 − x^{2t+1})^{-1}` (`wArr u`);
`Gser 5 = Gmaj`, the series of the step-`315` certificate. -/
def Gser (u k C n : Nat) : Int := conv (wArr u) (Vmaj k C) n

/-- The polynomial `(1 − x^h)/(1 − x^s) = Σ_{t < h/s} x^{ts}` (for `s ∣ h`), coefficient by
coefficient. -/
def tailGeo (s h n : Nat) : Int := if n < h ∧ n % s = 0 then 1 else 0

/-- `B_{u,h}(x) = Π_{t < u} (1 − x^h)/(1 − x^{2t+1})`, so that `(1 − x^h)^u T_u = B_{u,h}` when
every `2t + 1 < 2u` divides `h`; `B_{5,315}` is the polynomial `B` of the certificate. -/
def tailPoly (u h : Nat) : Nat → Int :=
  (List.range u).foldl (fun acc t => conv (tailGeo (2 * t + 1) h) acc) unitSer

/-- The denominators `1 − x^s` of `V_k`: `s = 1` (from `(1 − x)^{-1}`) and `s = 2, 4, …, 2(k + 1)`
(from `R_k` and `R_{k+1}`). -/
def tailDenoms (k : Nat) : List Nat := 1 :: (List.range (k + 1)).map (fun t => 2 * (t + 1))

/-- `[x^n]` of the sum of the numerators `N_{A,r}` of `R_H` (Equation `eq:marked-row`) whose
denominator is `1 − x^s`. -/
def tailNumAt (H s n : Nat) : Int :=
  ((List.range H).map (fun A => ((List.range (A / 2 + 1)).map (fun r =>
    if 2 * (H - 1 - A + 1 + r) = s then ratioNum H A r n else 0)).sum)).sum

/-- `[x^n] ρ_s`: the numerator of `V_k = C + Σ_s ρ_s(x)/(1 − x^s)` over the denominator
`1 − x^s`. -/
def tailNum (k s n : Nat) : Int :=
  (if s = 1 then -unitSer n else 0) -
    2 * (k : Int) * ((k : Int) + 1) * (tailNumAt k s n - tailNumAt (k + 1) s n)

/-- The degree bound `2d + r(r − 1) + m_0 E + 2(h d + r(d − r))` of the numerator `N_{A,r}` of
`R_H`, with `d = ⌊A/2⌋`, `h = H − 1 − A` and `E = h + 1 + r`. -/
def tailTermDeg (H A r : Nat) : Nat :=
  2 * (A / 2) + r * (r - 1) + (if A % 2 = 0 then 1 else 3) * (H - 1 - A + 1 + r) +
    2 * ((H - 1 - A) * (A / 2) + r * (A / 2 - r))

/-- The largest `tailTermDeg` over the numerators of `R_k` and `R_{k+1}`: every `ρ_s` vanishes
beyond it. -/
def tailNumDeg (k : Nat) : Nat :=
  ((List.range 2).map (fun e => ((List.range (k + e)).map (fun A =>
    ((List.range (A / 2 + 1)).map (fun r => tailTermDeg (k + e) A r)).foldr max 0)).foldr max 0)).foldr
    max 0

/-- The component `g_s = B_{u,h} ρ_s/((1 − x^s)(1 − x^h))` of `Δ_h^{u−1} G_u`. -/
def tailComp (u h k s : Nat) : Nat → Int := divX h (divX s (conv (tailPoly u h) (tailNum k s)))

/-- `Σ_s g_s(n)` over the denominators of `V_k`. -/
def tailCompSum (u h k n : Nat) : Int := ((tailDenoms k).map (fun s => tailComp u h k s n)).sum

/-- The residual period `p_s = s/gcd(s, h)`. -/
def tailPer (h s : Nat) : Nat := s / Nat.gcd s h

/-- The common scale `P_h = lcm_s p_s` over the denominators of `V_k`. -/
def tailScale (h k : Nat) : Nat :=
  (tailDenoms k).foldr (fun s acc => Nat.lcm (tailPer h s) acc) 1

/-- The increment `δ_s(i) = g_s(B + i + p_s h) − g_s(B + i)` over one residual period. -/
def tailDelta (u h k B s i : Nat) : Int :=
  tailComp u h k s (B + i + h * tailPer h s) - tailComp u h k s (B + i)

/-- The total slope `σ_i = Σ_s (P_h/p_s) δ_s(i)` at the residue `i`. -/
def tailSlope (u h k B i : Nat) : Int :=
  ((tailDenoms k).map (fun s =>
    ((tailScale h k / tailPer h s : Nat) : Int) * tailDelta u h k B s i)).sum

/-- The periodic part `φ_{s,i}(j) = P_h g_s(B + i + jh) − j (P_h/p_s) δ_s(i)`. -/
def tailPhi (u h k B s i j : Nat) : Int :=
  (tailScale h k : Int) * tailComp u h k s (B + i + h * j) -
    (j : Int) * ((tailScale h k / tailPer h s : Nat) : Int) * tailDelta u h k B s i

/-- `Σ_s φ_{s,i}(j mod p_s)`. -/
def tailPhiSum (u h k B i j : Nat) : Int :=
  ((tailDenoms k).map (fun s => tailPhi u h k B s i (j % tailPer h s))).sum

/-- The minimum `min_{0 ≤ j < p} f(j)` (and `f(0)` when `p = 0`). -/
def minUpTo (f : Nat → Int) (p : Nat) : Int := ((List.range p).map f).foldl min (f 0)

/-- The certified lower bound at the residue `i`:
`P_h C [x^{B+i}] B_{u,h}/(1 − x^h) + Σ_s min_{0 ≤ j < p_s} φ_{s,i}(j)`. -/
def tailMin (u h k C B i : Nat) : Int :=
  (tailScale h k : Int) * (C : Int) * divX h (tailPoly u h) (B + i) +
    ((tailDenoms k).map (fun s => minUpTo (tailPhi u h k B s i) (tailPer h s))).sum

end OddPartHooksQuZangConjectureFails.Spec
