/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.SpecDefsConv

/-!
# Frozen `Spec` definitions, Part 3: the Laurent and crossing algebra (`SpecDefsAsymp`)

Mirror of the Part 3 definitions in `Challenge.lean` for the exact finite identities in the proof
of Theorem `thm:compC-asymp`: binomial coefficients, the expressions `A_H`, `e_H`, `f_H` (for
`H ≥ 3`, the Laurent coefficients of `R_H` at `q = 1`) and the differences `D_a`, `D_e`, `D_f` of
Equation `eq:laurent`, the model function `F_k(y)` and its second-order root approximation. The
crossing definitions are generic over any field (core `Lean.Grind.Field`), so they apply to `ℝ`
with the parameter `c = 3/π²`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.Spec

/-! ## Part 3 companion definitions: the Laurent coefficients (Equation `eq:laurent`) -/

/-- The binomial coefficient `n choose k`, by Pascal's rule. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- The residue `A_H = Σ_{A=0}^{H−1} 1/(2(H − ⌈A/2⌉))` of `R_H` at `q = 1`. -/
def laurentA (H : Nat) : Rat :=
  ((List.range H).map (fun A => 1 / (2 * ((H - (A + 1) / 2 : Nat) : Rat)))).sum

/-- The rational expression `e_H = −(H + A_H)/2`; equals the constant Laurent coefficient of `R_H` at `q = 1` for `H ≥ 3` by the written expansion (not at `H = 1`). -/
def laurentE (H : Nat) : Rat := -((H : Rat) + laurentA H) / 2

/-- The rational expression `f_H = 1 + (H² − ⌊H²/4⌋)/6 − A_H/12`; equals the linear Laurent coefficient of `R_H` at `q = 1` for `H ≥ 3` by the written expansion (not at `H = 1, 2`). -/
def laurentF (H : Nat) : Rat :=
  1 + ((H * H - H * H / 4 : Nat) : Rat) / 6 - laurentA H / 12

/-- `D_a = s/(2K)` with `K = k(k + 1)` and the sign `s = (−1)^k` (Equation `eq:laurent`),
in any field; `k` and `s` are field elements, so no cast is needed. -/
def eqDa {α : Type} [Lean.Grind.Field α] (s k : α) : α := s / (2 * (k * (k + 1)))

/-- `D_e = 1/2 − D_a/2` (Equation `eq:laurent`). -/
def eqDe {α : Type} [Lean.Grind.Field α] (s k : α) : α := 1 / 2 - eqDa s k / 2

/-- `D_f = −k/4 − (3 + s)/24 − D_a/12` with `s = (−1)^k` (Equation `eq:laurent`). -/
def eqDf {α : Type} [Lean.Grind.Field α] (s k : α) : α := -k / 4 - (3 + s) / 24 - eqDa s k / 12

/-! ## Part 3 companion definitions: the crossing algebra (Theorem `thm:compC-asymp`) -/

/-- The model function `F_k(y) = 1 − y − (k/2 + 1/6)/(K y) − c/K` with `K = k(k + 1)`, in any
field; the theorem uses `c = 3/π²` in `ℝ`. -/
def Fk {α : Type} [Lean.Grind.Field α] (k c y : α) : α :=
  1 - y - (k / 2 + 1 / 6) / (k * (k + 1) * y) - c / (k * (k + 1))

/-- The second-order root approximation `y_2(k) = 1 − 1/(2k) + (1/12 − c)/k²`. -/
def y2 {α : Type} [Lean.Grind.Field α] (k c : α) : α := 1 - 1 / (2 * k) + (1 / 12 - c) / (k * k)

end OddPartHooksQuZangConjectureFails.Spec
