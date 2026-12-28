/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.Defs

/-!
# Definitions for the fixed-complement decomposition (Companion B)

Pure-`Init` (zero Mathlib imports) computable definitions of the quantities in the
fixed-complement decomposition `b(H, H + c) = [c even] Plin(H, c) + R_{H mod 2}(c) + C(c)`
for `H ≥ max(c, 1)`:

- `partsGen`, `allParts`: all partitions of `s` (weakly decreasing lists of positive parts);
- `pcount`, `Tcount`, `Fcount`: `p(s)`, the total number of parts `T(s)` and
  `F(s) = Σ_{ν ⊢ s} ⌊ℓ(ν)/2⌋`;
- `Plin H c`: the signed sum `Σ_{ν ⊢ c/2} ⌊(H + 1 − ℓ(ν) − 2ν_1)/2⌋` (integer floor), which is the
  corner count when `c` is even and `H ≥ c`;
- `oneOddSize`, `Ccount`: partitions in which exactly one size of odd part occurs (OEIS A090868
  for `c ≥ 1`, and `Ccount 0 = 0`);
- `Rrow ε c`: the coefficient of `x^c` in
  `Σ_{j ≥ 2} x^{j−1} W_j(x) Σ_{h ≡ j − ε (mod 2)} x^{h(w_j − 1)} / ∏_{i ≤ h}(1 − x^{2i})`,
  read combinatorially: `W_j` enumerates the odd-part partitions `W` with parts `< j`, and the
  inner series enumerates the `h` leg rows `b_1 ≥ ⋯ ≥ b_h ≥ j` (odd) through the even parts
  `e_t = b_t − 1 ≥ w_j − 1`, with weight `Σ e_t`.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails

/-- `partsGen f n m`: with fuel `f ≥ n`, the partitions of `n` into positive parts with largest
part at most `m`, each as a weakly decreasing list. -/
def partsGen : Nat → Nat → Nat → List (List Nat)
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | f + 1, n + 1, m =>
    (List.range' 1 (min (n + 1) m)).flatMap
      (fun a => (partsGen f (n + 1 - a) a).map (a :: ·))

/-- All partitions of `s`. -/
def allParts (s : Nat) : List (List Nat) := partsGen s s s

/-- The partition function `p(s)`. -/
def pcount (s : Nat) : Nat := (allParts s).length

/-- `T(s)`: the total number of parts over all partitions of `s`. -/
def Tcount (s : Nat) : Nat := ((allParts s).map List.length).sum

/-- `F(s) = Σ_{ν ⊢ s} ⌊ℓ(ν)/2⌋`. -/
def Fcount (s : Nat) : Nat := ((allParts s).map (fun ν => ν.length / 2)).sum

/-- The corner term `Plin(H, c) = Σ_{ν ⊢ c/2} ⌊(H + 1 − ℓ(ν) − 2ν_1)/2⌋` (used for even `c`;
`ν_1 = 0` for the empty partition; `/` on `Int` is the floor for the divisor `2`). -/
def Plin (H c : Nat) : Int :=
  ((allParts (c / 2)).map
    (fun ν => ((H : Int) + 1 - (ν.length : Int) - 2 * (ν.headD 0 : Int)) / 2)).sum

/-- `true` exactly when the set of odd parts of `ν` has one element. -/
def oneOddSize (ν : List Nat) : Bool :=
  match ν.filter (fun a => a % 2 == 1) with
  | [] => false
  | a :: t => t.all (fun x => x == a)

/-- The first-column term `C(c)`: the number of partitions of `c` in which exactly one size
of odd part occurs (OEIS A090868 for `c ≥ 1`; `Ccount 0 = 0`). -/
def Ccount (c : Nat) : Nat := ((allParts c).filter oneOddSize).length

/-- The first-column count `[x^c] Σ_{a ≥ 0 even} (O_{>a}(x) − 1) E_{≤a}(x)`: pairs `(U, V)` with
`U` a nonempty partition into odd parts `≥ a + 1` and `V` a partition into even parts `≤ a`,
`|U| + |V| = c`, summed over even `a`. -/
def Ccol (c : Nat) : Nat :=
  (((List.range c).filter (fun a => a % 2 == 0)).map (fun a =>
    ((List.range' (a + 1) (c - a)).map (fun u =>
      ((allParts u).filter (fun U => U.all (fun x => x % 2 == 1 && decide (a + 1 ≤ x)))).length *
      ((allParts (c - u)).filter (fun V => V.all (fun x => x % 2 == 0 && decide (x ≤ a)))).length)).sum)).sum

/-- The first-row term `R_ε(c)`: the number of triples `(j, W, e)` with `2 ≤ j`, `W` a partition
into odd parts `< j`, and `e` a partition into `h` even parts `e_t` with `e_t + 1 ≥ j`, such that
`h ≡ j − ε (mod 2)` and `(j − 1) + |W| + |e| = c`. -/
def Rrow (ε c : Nat) : Nat :=
  ((List.range' 2 c).map (fun j =>
    ((List.range (c + 2 - j)).map (fun m =>
      ((allParts m).filter (fun w => w.all (fun x => x % 2 == 1 && decide (x < j)))).length *
      ((allParts (c + 1 - j - m)).filter (fun e =>
        e.all (fun x => x % 2 == 0 && decide (j ≤ x + 1)) &&
          (e.length + ε + j) % 2 == 0)).length)).sum)).sum

end OddPartHooksQuZangConjectureFails
