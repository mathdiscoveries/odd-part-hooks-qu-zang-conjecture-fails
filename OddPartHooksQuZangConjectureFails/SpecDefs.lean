/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Frozen `Spec` definitions (`OddPartHooksQuZangConjectureFails.SpecDefs`)

Exact mirror of the definitions in `Challenge.lean` with identical import closure
(`Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`), ensuring `List.sum` and all
typeclass instances elaborate bit-for-bit identically to `Challenge.lean` for the kernel
Spec comparator.

Generated and checked by AI systems.
-/

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.Spec

/-- `gen f n m`: with fuel `f ≥ n`, the odd-part partitions of `n` with largest part at most
`m`, the first part running over the odd `1 ≤ a ≤ min n m`. -/
def gen : Nat → Nat → Nat → List (List Nat)
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | f + 1, n + 1, m =>
    ((List.range' 1 (min (n + 1) m)).filter (fun a => a % 2 == 1)).flatMap
      (fun a => (gen f (n + 1 - a) a).map (a :: ·))

/-- `OddPart(n)`, as an explicit list. -/
def oddParts (n : Nat) : List (List Nat) := gen n n n

/-- The conjugate `λ'_j = #{i : λ_i ≥ j}`. -/
def conj (l : List Nat) (j : Nat) : Nat := (l.filter (fun a => decide (j ≤ a))).length

/-- The hook length `h(i, j) = λ_i − j + λ'_j − i + 1`, 1-indexed. -/
def hook (l : List Nat) (i j : Nat) : Nat := (l.getD (i - 1) 0 - j) + (conj l j - i) + 1

/-- The cells `(i, j)`, `1 ≤ i ≤ ℓ`, `1 ≤ j ≤ λ_i`. -/
def cells (l : List Nat) : List (Nat × Nat) :=
  (List.range' 1 l.length).flatMap
    (fun i => (List.range' 1 (l.getD (i - 1) 0)).map (fun j => (i, j)))

/-- The hook lengths of `l`, one entry per cell. -/
def hooks (l : List Nat) : List Nat := (cells l).map (fun c => hook l c.1 c.2)

/-- `b(k, n)`: the number of cells of hook length `k` over all partitions of `n` into odd
parts (`b_{2,k}(n)` of Singh–Barman and Qu–Zang). -/
def b (k n : Nat) : Nat := ((oddParts n).map (fun l => (hooks l).count k)).sum

/-- Qu–Zang Conjecture 1.7: for even `k ≥ 8`, `b(k, n) ≥ b(k + 1, n)` for all `n ≠ k + 1`. -/
def Conjecture17 : Prop :=
  ∀ k n : Nat, k % 2 = 0 → 8 ≤ k → n ≠ k + 1 → b (k + 1) n ≤ b k n

/-- The certified band ends `c_max(k)` for even `8 ≤ k ≤ 60` (note D1 §2 (iv); falsify-ZL
`band-all.log`). Other arguments map to `0` and are never used. -/
def cmax : Nat → Nat
  | 8 => 0 | 10 => 5 | 12 => 7 | 14 => 9 | 16 => 13 | 18 => 15 | 20 => 19 | 22 => 21
  | 24 => 25 | 26 => 29 | 28 => 33 | 30 => 39 | 32 => 43 | 34 => 47 | 36 => 53 | 38 => 57
  | 40 => 63 | 42 => 69 | 44 => 75 | 46 => 81 | 48 => 87 | 50 => 93 | 52 => 99 | 54 => 107
  | 56 => 113 | 58 => 121 | 60 => 129 | _ => 0

/-! ## Companion definitions (Theorem `thm:compB`, Lemma `lem:divisor`) -/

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

/-- Number of divisors `τ(j)`. -/
def tauL (j : Nat) : Nat := ((List.range' 1 j).filter (fun d => j % d == 0)).length

/-- Sum of divisors `σ(j)`. -/
def sigmaL (j : Nat) : Nat := ((List.range' 1 j).filter (fun d => j % d == 0)).sum

/-- `Σ_{r ≥ 2} (λ_r − 1)`: the complement of the corner hook (Lemma `lem:outside`(a)). -/
def cornerRest (l : List Nat) : Nat := ((l.drop 1).map (fun a => a - 1)).sum

/-- `(j − 1) + Σ_{r ≥ 2} (λ_r − [λ_r ≥ j])`: the complement of the first-row hook at column `j`
(Lemma `lem:outside`(b)). -/
def rowRest (l : List Nat) (j : Nat) : Nat :=
  (j - 1) + ((l.drop 1).map (fun a => a - if j ≤ a then 1 else 0)).sum

/-- `Σ_{r < i} λ_r + Σ_{r > i} (λ_r − 1)`: the complement of the first-column hook at row `i`
(Lemma `lem:outside`(c)). -/
def colRest (l : List Nat) (i : Nat) : Nat :=
  (l.take (i - 1)).sum + ((l.drop i).map (fun a => a - 1)).sum

/-- `Σ_{j=1}^{J} max(8 τ(j) − σ(j), 0)` (truncated subtraction). -/
def tauSigmaExcess (J : Nat) : Nat := ((List.range' 1 J).map (fun j => 8 * tauL j - sigmaL j)).sum

/-- `Σ_{j=1}^{s} τ(j) p(s − j)`. -/
def tauConv (s : Nat) : Nat := ((List.range' 1 s).map (fun j => tauL j * pcount (s - j))).sum

/-- `Σ_{j=1}^{s} σ(j) p(s − j)`. -/
def sigmaConv (s : Nat) : Nat := ((List.range' 1 s).map (fun j => sigmaL j * pcount (s - j))).sum

/-! ## Part 2 companion definitions (Theorems `thm:compD` and `thm:compC-finite`) -/

/-- The endpoint sign at a single complement `c` (Theorem `thm:compD`): `D(20, 20 + c) < 0` for
odd `c ≤ 19`, `D(c + 1, 2c + 1) < 0` for odd `21 ≤ c ≤ 663`, `D(c, 2c) ≥ 0` for even
`2 ≤ c ≤ 662`, and no condition (`True`) for `c = 0` or `c ≥ 664`, where the endpoint is proved
for every `c`. All `663` signs for `1 ≤ c ≤ 663` (and every `c : Nat`) are proved unconditionally
inside the Lean 4 kernel by `CompDEndpoints.compD_endpoint`. -/
def CompDEndpointAt (c : Nat) : Prop :=
  if c ≤ 19 then
    if c % 2 = 1 then b 20 (20 + c) < b 21 (20 + c)
    else if 2 ≤ c then b (c + 1) (c + c) ≤ b c (c + c)
    else True
  else if c ≤ 663 then
    if c % 2 = 1 then b (c + 1) (c + 1 + c) < b (c + 2) (c + 1 + c)
    else b (c + 1) (c + c) ≤ b c (c + c)
  else True

/-- `q(n)`: the number of partitions of `n` into odd parts. -/
def qodd (n : Nat) : Nat := (oddParts n).length

/-- `Q_1(n) = Σ_{i=0}^{n} q(i)`. -/
def Qsum (n : Nat) : Nat := ((List.range (n + 1)).map qodd).sum

/-- The truncated window `Σ_{j=0}^{J} q(M − j)`. -/
def qWindow (M J : Nat) : Nat := ((List.range (J + 1)).map (fun j => qodd (M - j))).sum

/-- The backward step-`h` difference with zero extension below `0`:
`(Δ_h a)(n) = a(n) − a(n − h)` for `n ≥ h`, and `a(n)` for `n < h`. -/
def bdiff (h : Nat) (a : Nat → Int) (n : Nat) : Int := if h ≤ n then a n - a (n - h) else a n

/-- The `t`-fold backward step-`h` difference `Δ_h^t a`. -/
def bdiffIter (h : Nat) : Nat → (Nat → Int) → Nat → Int
  | 0, a => a
  | t + 1, a => bdiff h (bdiffIter h t a)

end OddPartHooksQuZangConjectureFails.Spec
