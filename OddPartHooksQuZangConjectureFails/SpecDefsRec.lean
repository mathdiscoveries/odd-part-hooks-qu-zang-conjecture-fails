/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.SpecDefs

/-!
# Zero-import frozen `Spec` definitions, round 3: the endpoint recurrences (`SpecDefsRec`)

Pure-`Init` mirror of the round 3 definitions in `Challenge.lean` for Theorem `thm:compD`:
the coefficient recurrences of `compute_img01_gmp` and the evaluation `img01_eval` in the
archived checker `verify_marked_positive.c`, written loop for loop as power-series operations.
Each in-place pass `f[n] += f[n − a]` (ascending `n`) is `divX a`, each pass `f[n] −= f[n − a]`
is `divXNeg a`, and every array is a coefficient function `Nat → Int`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.Spec

/-! ## Round 3 companion definitions: the recurrences of `compute_img01_gmp` -/

/-- The coefficient `[x^n] f(x) g(x)` of a product of two power series. -/
def conv (f g : Nat → Int) (n : Nat) : Int :=
  ((List.range (n + 1)).map (fun i => f i * g (n - i))).sum

/-- Division by `1 − x^a`: `(divX a f)(n) = Σ_{0 ≤ j ≤ n/a} f(n − j a)`, the array left by the
in-place pass `f[n] += f[n − a]` for `n = a, a + 1, …` (for `a ≥ 1`). -/
def divX (a : Nat) (f : Nat → Int) (n : Nat) : Int :=
  ((List.range (n / a + 1)).map (fun j => f (n - j * a))).sum

/-- Division by `1 + x^a`: `(divXNeg a f)(n) = Σ_{0 ≤ j ≤ n/a} (−1)^j f(n − j a)`, the array left
by the in-place pass `f[n] −= f[n − a]` for `n = a, a + 1, …` (for `a ≥ 1`). -/
def divXNeg (a : Nat) (f : Nat → Int) (n : Nat) : Int :=
  ((List.range (n / a + 1)).map (fun j => if j % 2 = 0 then f (n - j * a) else -f (n - j * a))).sum

/-- The power series `1`. -/
def unitSer (n : Nat) : Int := if n = 0 then 1 else 0

/-- `p_arr` after the passes for the parts `1, …, m`: `pArr m = Π_{a ≤ m} (1 − x^a)^{-1}`. -/
def pArr : Nat → Nat → Int
  | 0 => unitSer
  | m + 1 => divX (m + 1) (pArr m)

/-- `alt_arr` after the passes for `1, …, m`: `altArr m = Π_{a ≤ m} (1 + x^a)^{-1}`. -/
def altArr : Nat → Nat → Int
  | 0 => unitSer
  | m + 1 => divXNeg (m + 1) (altArr m)

/-- `O(s) = (p(s) − alt(s))/2` (`O_arr`), from the arrays after the passes for `1, …, s`. -/
def oArr (s : Nat) : Int := (pArr s s - altArr s s) / 2

/-- `L(s) = Σ_{j=1}^{s} τ(j) p(s − j)` (`L_arr`). -/
def lArr (s : Nat) : Int :=
  ((List.range' 1 s).map (fun j => (tauL j : Int) * pArr s (s - j))).sum

/-- `d_odd(N)`: the number of odd divisors of `N`. -/
def doddL (N : Nat) : Nat :=
  ((List.range' 1 N).filter (fun d => d % 2 == 1 && N % d == 0)).length

/-- `C(c) = Σ_{s ≥ 0, 2s < c} p(s) d_odd(c − 2s)` (`C_arr`). -/
def cArr (c : Nat) : Int :=
  ((List.range ((c + 1) / 2)).map (fun s => pArr s s * (doddL (c - 2 * s) : Int))).sum

/-- `W` after the passes for the odd parts `1, 3, …, 2u − 1`:
`wArr u = Π_{r=1}^{u} (1 − x^{2r−1})^{-1}`. -/
def wArr : Nat → Nat → Int
  | 0 => unitSer
  | u + 1 => divX (2 * u + 1) (wArr u)

/-- `inv_q2` after the passes for `2, 4, …, 2ℓ`: `invArr ℓ = 1/(x²; x²)_ℓ`. -/
def invArr : Nat → Nat → Int
  | 0 => unitSer
  | l + 1 => divX (2 * (l + 1)) (invArr l)

/-- `S_{u,e}(x) = Σ_{ℓ ≥ 0, ℓ ≡ e (mod 2)} x^{2uℓ}/(x²; x²)_ℓ` (`S0` for `e = 0`, `S1` for
`e = 1`). -/
def sArr (u e n : Nat) : Int :=
  ((List.range (n + 1)).map (fun l =>
    if l % 2 = e ∧ 2 * u * l ≤ n then invArr l (n - 2 * u * l) else 0)).sum

/-- `R_ε(c) = Σ_{u ≥ 1} [x^c] W_u(x) (x^{2u−1} S_{u,ε}(x) + x^{2u} S_{u,1−ε}(x))` (`R0_arr` for
`ε = 0`, `R1_arr` for `ε = 1`). -/
def rArr (ε c : Nat) : Int :=
  ((List.range' 1 c).map (fun u =>
    (if 2 * u - 1 ≤ c then conv (wArr u) (sArr u ε) (c - (2 * u - 1)) else 0) +
      (if 2 * u ≤ c then conv (wArr u) (sArr u (1 - ε)) (c - 2 * u) else 0))).sum

/-- `img01_eval(H, c)`: `C(c) + R_{H mod 2}(c)`, plus for even `c = 2s` the corner term
`(H p(s) − 3L(s) + O(s))/2` (even `H`) or `((H + 1) p(s) − 3L(s) − O(s))/2` (odd `H`). -/
def img01 (H c : Nat) : Int :=
  cArr c + rArr (H % 2) c +
    if c % 2 = 0 then
      (if H % 2 = 0 then
        ((H : Int) * pArr (c / 2) (c / 2) - 3 * lArr (c / 2) + oArr (c / 2)) / 2
      else
        (((H : Int) + 1) * pArr (c / 2) (c / 2) - 3 * lArr (c / 2) - oArr (c / 2)) / 2)
    else 0

/-- The finite endpoint check of `verify_marked_positive.c` at complement `c`, through
`img01`: `D(20, 20 + c) < 0` for odd `c ≤ 19`, `D(c + 1, 2c + 1) < 0` for odd `21 ≤ c ≤ 663`, and
`D(c, 2c) ≥ 0` for even `2 ≤ c ≤ 662`, each `b(k + 1, k + c)` read as `img01 (k + 1) (c − 1)`. -/
def endpointCheck (c : Nat) : Bool :=
  if c ≤ 19 then
    if c % 2 = 1 then decide (img01 20 c < img01 21 (c - 1))
    else if 2 ≤ c then decide (img01 (c + 1) (c - 1) ≤ img01 c c)
    else true
  else if c ≤ 663 then
    if c % 2 = 1 then decide (img01 (c + 1) c < img01 (c + 2) (c - 1))
    else decide (img01 (c + 1) (c - 1) ≤ img01 c c)
  else true

/-! ## Round 3 companion definitions: the finite `q`-Pochhammer symbol of the even grid

Placed with the checker recurrences so that `qpoch` shares the equation compiler's matcher with
`pArr` exactly as it does in the single-module `Challenge.lean`. -/

/-- Multiplication by `1 − x^a`. -/
def mulOneMinus (a : Nat) (f : Nat → Int) (n : Nat) : Int :=
  f n - if a ≤ n then f (n - a) else 0

/-- The finite `q`-Pochhammer symbol `(x^a; x)_d = Π_{i < d} (1 − x^{a + i})`. -/
def qpoch (a : Nat) : Nat → Nat → Int
  | 0 => unitSer
  | d + 1 => mulOneMinus (a + d) (qpoch a d)

end OddPartHooksQuZangConjectureFails.Spec
