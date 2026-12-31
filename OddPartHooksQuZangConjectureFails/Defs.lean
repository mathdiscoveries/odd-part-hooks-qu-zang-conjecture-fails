/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Shared definitions for `OddPartHooksQuZangConjectureFails`

Computable definitions of the odd-part partitions, their hook lengths, the count `b(k, n)`,
Conjecture 1.7 and the band ends `c_max(k)`.
This module uses only Lean core (zero Mathlib imports). The generator `gen` recurses on its fuel,
and no other definition here is recursive. The auxiliary predicate `IsOddPartition` has no
counterpart in `Challenge.lean`.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails

/-- `λ = (λ_1 ≥ … ≥ λ_ℓ ≥ 1)` is a partition of `n` with every `λ_i` odd. -/
def IsOddPartition (n : Nat) (l : List Nat) : Prop :=
  l.Pairwise (· ≥ ·) ∧ (∀ a ∈ l, a % 2 = 1) ∧ l.sum = n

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

/-- The certified band ends `c_max(k)` for even `8 ≤ k ≤ 60`, proved in theorem `bands`
(part (iv)). Other arguments map to `0` and are never used. -/
def cmax : Nat → Nat
  | 8 => 0 | 10 => 5 | 12 => 7 | 14 => 9 | 16 => 13 | 18 => 15 | 20 => 19 | 22 => 21
  | 24 => 25 | 26 => 29 | 28 => 33 | 30 => 39 | 32 => 43 | 34 => 47 | 36 => 53 | 38 => 57
  | 40 => 63 | 42 => 69 | 44 => 75 | 46 => 81 | 48 => 87 | 50 => 93 | 52 => 99 | 54 => 107
  | 56 => 113 | 58 => 121 | 60 => 129 | _ => 0

end OddPartHooksQuZangConjectureFails
