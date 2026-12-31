/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-!
# Frozen statements: Qu–Zang Conjecture 1.7 fails (core parts (i)–(iv))

Frozen statements for `odd-part-hooks-qu-zang-conjecture-fails`: the core parts (i)–(iv), which are
the witness, the line `n = k + 3`, the least failure and the exact bands with the case `k = 8`,
extended through unconditional `thm:compD` and `thm:compC-asymp`.
It imports only `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic` (for `ℝ`, `Real.pi`,
and `Real.sqrt`) and is not part of the library; `SpecDefs*.lean` carry the exact same
definitions, and the library's statements are compared against this file.

Source of the conjecture: Qu and Zang, arXiv:2501.13753v1, p. 3, and J. Number Theory 280
(2026) 455–480, p. 458: "Conjecture 1.7. For even k ≥ 8, b2,k (n) ≥ b2,k+1 (n) for all n ≥ 0 and
n ≠ k + 1." Their definition: "Let bt,i (n) denote the number of hooks of length i in all
t-regular partitions of n"; for t = 2, the t-regular partitions are exactly the partitions into
odd parts. All hook counts here use those diagrams.

Conventions: a partition is a `List Nat` `(λ_1, …, λ_ℓ)`; cells `(i, j)` are 1-indexed;
parity is `a % 2 = 1` (odd) and `k % 2 = 0` (even).

Draft 2 additions: the Outside-Cell Lemma (parts (a)–(d)), the exact line threshold
`fails_at_line_iff`, the uniqueness `least_failure_unique` at `n = 13` (among even `k ≥ 8` with `n ≠ k + 1`), and the divisor and
partition-function inequalities behind the first-column bound of Theorem `thm:compD`, with the
companion definitions `partsGen`, `allParts`, `pcount`, `Tcount`, `Fcount`, `Plin`,
`oneOddSize`, `Ccount`, `Ccol`, `Rrow`, `tauL` and `sigmaL`.

Companion Stage-2 additions: the universal part of Theorem `thm:compD` (`U(c) ≥ 0`, the bound
`U(2s + 1) ≤ p(s) + T(s)`, both endpoint inequalities for `c ≥ 664`, the slopes in `k`, and the
lifting of the endpoint sign `CompDEndpointAt c` at each complement `c ≥ 1` to every even `k ≥ 20`
with `k ≥ c`), and the exact implications of Theorem `thm:compC-finite` from its atomic inputs at a
single `n` (log-concavity of `q` below `n`, the majorant at `n`, the ratio floor and the prefix),
with the definitions `CompDEndpointAt`, `qodd`, `Qsum`, `qWindow`, `bdiff` and `bdiffIter`.

Companion Stage-3 additions: the coefficient recurrences of the archived endpoint checker
(`compute_img01_gmp` and `img01_eval` in `verify_marked_positive.c`) with their correctness
(`pArr_eq` through `img01_eq`), the equivalence of its endpoint test with `CompDEndpointAt`
and the endpoint signs for `c ≤ 19`; the marked-row ratio `R_H`, the majorant convolution
`(P/T) G = P V_k` and its specialization to the majorant of Theorem `thm:compC-finite`; and the
exact finite identities of the proof of Theorem `thm:compC-asymp` (the Laurent differences,
the binomial cancellations, the even-grid collapse and the crossing algebra of `F_k`, the
last generic over an ordered field), with the definitions of `SpecDefsRec`, `SpecDefsConv`
and `SpecDefsAsymp`.

Companion Stage-4 additions: the periodic-residue tail of the step-`h` majorant certificate of
Theorem `thm:compC-finite`, for `u ≥ 1`, `G_u = T_u V_k` with `T_u = Π_{t < u} (1 − x^{2t+1})^{-1}`
and any period `h ≥ 1` divisible by `1, 3, …, 2u − 1` (the certificate is `u = 5`, `h = 315`, where
`Gser 5 = Gmaj`): the decomposition of `Δ_h^{u−1} G_u` as `C B_{u,h}/(1 − x^h)` plus the components
`B_{u,h} ρ_s/((1 − x^s)(1 − x^h))`, and, from any `B ≥ u h + deg ρ` on, its residue form with
periodic parts and slopes, the implication from the finite residue checks to the tail hypothesis
`htail` of `nonneg_of_bdiff_cert`, and the chain from these checks, the boundary block and the
prefix below `B` to `G_u ≥ 0` and, for `k ≥ 1`, to the majorant, with the definitions of
`SpecDefsTail`.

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
/-- **(i)** The witness: `b(10, 13) = 5 < 6 = b(11, 13)`. -/
theorem witness : b 10 13 = 5 ∧ b 11 13 = 6 := by
  sorry
/-- **(ii)** The line `n = k + 3`: for every `k ≥ 3`, `b(k, k + 3) = 5` and
`b(k + 1, k + 3) = ⌊(k + 3)/2⌋`. -/
theorem line (k : Nat) (hk : 3 ≤ k) : b k (k + 3) = 5 ∧ b (k + 1) (k + 3) = (k + 3) / 2 := by
  sorry
/-- **(ii), consequence** The inequality fails at `n = k + 3` for every even `k ≥ 10`. -/
theorem fails_at_line (k : Nat) (he : k % 2 = 0) (hk : 10 ≤ k) :
    b k (k + 3) < b (k + 1) (k + 3) := by
  sorry
/-- Conjecture 1.7 is false. -/
theorem conjecture17_false : ¬ Conjecture17 := by
  sorry
/-- **(iii)** `n = 13` is the least failure over all even `k ≥ 8` with `n ≠ k + 1`. -/
theorem least_failure (k n : Nat) (he : k % 2 = 0) (hk : 8 ≤ k) (hn : n ≠ k + 1)
    (hfail : b k n < b (k + 1) n) : 13 ≤ n := by
  sorry
/-- The certified band ends `c_max(k)` for even `8 ≤ k ≤ 60`, proved in theorem `bands`
(part (iv)). Other arguments map to `0` and are never used. -/
def cmax : Nat → Nat
  | 8 => 0 | 10 => 5 | 12 => 7 | 14 => 9 | 16 => 13 | 18 => 15 | 20 => 19 | 22 => 21
  | 24 => 25 | 26 => 29 | 28 => 33 | 30 => 39 | 32 => 43 | 34 => 47 | 36 => 53 | 38 => 57
  | 40 => 63 | 42 => 69 | 44 => 75 | 46 => 81 | 48 => 87 | 50 => 93 | 52 => 99 | 54 => 107
  | 56 => 113 | 58 => 121 | 60 => 129 | _ => 0
/-- **(iv), k = 8** The conjecture holds at `k = 8` for every `n ≠ 9`. -/
theorem k_eight (n : Nat) (hn : n ≠ 9) : b 9 n ≤ b 8 n := by
  sorry
/-- **(iv), bands** For every even `8 ≤ k ≤ 60` and every `n ≠ k + 1`, the inequality fails
exactly at `n = k + c` with `c` odd and `3 ≤ c ≤ c_max(k)`. -/
theorem bands (k n : Nat) (he : k % 2 = 0) (hk₁ : 8 ≤ k) (hk₂ : k ≤ 60) (hn : n ≠ k + 1) :
    b k n < b (k + 1) n ↔ (k + 3 ≤ n ∧ (n - k) % 2 = 1 ∧ n - k ≤ cmax k) := by
  sorry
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
/-! ## Outside-Cell Lemma (`lem:outside`) -/
/-- Lemma (a), corner `(1, 1)`: the complement is `Σ_{r ≥ 2} (λ_r − 1)` and is even. -/
theorem outside_corner {n : Nat} {l : List Nat} (hl : l ∈ oddParts n) (hc : (1, 1) ∈ cells l) :
    n - hook l 1 1 = cornerRest l ∧ (n - hook l 1 1) % 2 = 0 := by
  sorry
/-- Lemma (b), first row `(1, j)`, `j ≥ 2`. -/
theorem outside_first_row {n : Nat} {l : List Nat} {j : Nat} (hl : l ∈ oddParts n) (hc : (1, j) ∈ cells l) (hj : 2 ≤ j) :
    n - hook l 1 j = rowRest l j ∧
      ∀ a ∈ l.drop 1, 1 ≤ a - if j ≤ a then 1 else 0 := by
  sorry
/-- Lemma (c), first column `(i, 1)`, `i ≥ 2`. -/
theorem outside_first_col {n : Nat} {l : List Nat} {i : Nat} (hl : l ∈ oddParts n) (hc : (i, 1) ∈ cells l) (hi : 2 ≤ i) :
    n - hook l i 1 = colRest l i := by
  sorry
/-- Lemma (d), interior `(i, j)`, `i, j ≥ 2`. -/
theorem outside_interior {n : Nat} {l : List Nat} {i j : Nat} (hl : l ∈ oddParts n) (hc : (i, j) ∈ cells l) (hi : 2 ≤ i) (hj : 2 ≤ j) :
    l.getD (i - 1) 0 + (conj l j - i + 1) * (j - 1) ≤ n - hook l i j ∧
      hook l i j + 2 ≤ n - hook l i j ∧ 4 ≤ n - hook l i j := by
  sorry
/-! ## Exact threshold on the line and uniqueness at `n = 13` -/
/-- On the line `n = k + 3` (`k ≥ 3`), `b(k, n) < b(k + 1, n)` exactly when `k ≥ 9`. -/
theorem fails_at_line_iff (k : Nat) (hk : 3 ≤ k) :
    b k (k + 3) < b (k + 1) (k + 3) ↔ 9 ≤ k := by
  sorry
/-- At `n = 13`, the only even `k ≥ 8` with `13 ≠ k + 1` and `b(k, 13) < b(k + 1, 13)` is
`k = 10`. -/
theorem least_failure_unique (k : Nat) (he : k % 2 = 0) (hk : 8 ≤ k) (hn : 13 ≠ k + 1)
    (hfail : b k 13 < b (k + 1) 13) : k = 10 := by
  sorry
/-! ## Divisor cutoff (`lem:divisor`) and the first-column bound -/
/-- `8 τ(j) ≤ σ(j)` for every `j ≥ 64`. -/
theorem tau_sigma_tail (j : Nat) (hj : 64 ≤ j) : 8 * tauL j ≤ sigmaL j := by
  sorry
/-- The positive values of `8 τ(j) − σ(j)` over `1 ≤ j ≤ 63` sum to `199`. -/
theorem tau_sigma_head : tauSigmaExcess 63 = 199 := by
  sorry
/-- The partition function is nondecreasing. -/
theorem pcount_mono {s t : Nat} (h : s ≤ t) : pcount s ≤ pcount t := by
  sorry
/-- `T(s) = Σ_{j=1}^{s} τ(j) p(s − j)`. -/
theorem Tcount_eq_sum_tau (s : Nat) :
    Tcount s = tauConv s := by
  sorry
/-- `s p(s) = Σ_{j=1}^{s} σ(j) p(s − j)`. -/
theorem mul_pcount_eq_sum_sigma (s : Nat) :
    s * pcount s = sigmaConv s := by
  sorry
/-- `8 T(s) ≤ (s + 199) p(s)` for every `s`. -/
theorem eight_T_le (s : Nat) : 8 * Tcount s ≤ (s + 199) * pcount s := by
  sorry
/-- `5 T(s) < s p(s)` for every `s ≥ 332`. -/
theorem five_T_lt (s : Nat) (hs : 332 ≤ s) : 5 * Tcount s < s * pcount s := by
  sorry
/-- `C(2s + 1) ≤ p(s) + 2 T(s)`. -/
theorem Ccount_odd_le (s : Nat) : Ccount (2 * s + 1) ≤ pcount s + 2 * Tcount s := by
  sorry
/-! ## Fixed-complement decomposition (`thm:compB`) -/
/-- Closed form of the corner term for even `H`: `Plin(H, c) = p(s) H/2 − T(s) − F(s)`, `s = ⌊c/2⌋`. -/
theorem Plin_even (H c : Nat) (hH : H % 2 = 0) :
    Plin H c = (pcount (c / 2) : Int) * ((H / 2 : Nat) : Int) - (Tcount (c / 2) : Int)
      - (Fcount (c / 2) : Int) := by
  sorry
/-- Closed form of the corner term for odd `H`: `Plin(H, c) = p(s) (H+1)/2 − 2T(s) + F(s)`. -/
theorem Plin_odd (H c : Nat) (hH : H % 2 = 1) :
    Plin H c = (pcount (c / 2) : Int) * (((H + 1) / 2 : Nat) : Int) - 2 * (Tcount (c / 2) : Int)
      + (Fcount (c / 2) : Int) := by
  sorry
/-- The first-column generating-function count equals the number of partitions of `c` in which
exactly one size of odd part occurs (OEIS A090868). -/
theorem Ccol_eq_Ccount (c : Nat) : Ccol c = Ccount c := by
  sorry
/-- **Fixed-complement decomposition.** For `c ≤ H` and `1 ≤ H`,
`b(H, H + c) = [c even] Plin(H, c) + R_{H mod 2}(c) + C(c)`. -/
theorem compB (c H : Nat) (hc : c ≤ H) (h1 : 1 ≤ H) : (b H (H + c) : Int) =
      (if c % 2 = 0 then Plin H c else 0) + (Rrow (H % 2) c : Int) + (Ccount c : Int) := by
  sorry
/-- **Sharpness at `H = c − 1`.** The count exceeds the formula by `1` for even `c` and falls
short of it by `1` for odd `c`. -/
theorem compB_sharp (c : Nat) (hc : 2 ≤ c) : (b (c - 1) (2 * c - 1) : Int) =
      (if c % 2 = 0 then Plin (c - 1) c else 0) + (Rrow ((c - 1) % 2) c : Int) + (Ccount c : Int)
        + (if c % 2 = 0 then 1 else -1) := by
  sorry
/-- For odd `c`, `b(H, H + c)` depends on `H ≥ c` only through `H mod 2`. -/
theorem compB_odd_parity (c H : Nat) (hc : c % 2 = 1) (hH : c ≤ H) :
    b (H + 2) (H + 2 + c) = b H (H + c) := by
  sorry
/-- For even `c`, `c ≤ H` and `1 ≤ H`, `b(H, H + c)` grows by `p(c/2)` per step `H ↦ H + 2`. -/
theorem compB_even_affine (c H : Nat) (hc : c % 2 = 0) (hH : c ≤ H) (h1 : 1 ≤ H) :
    (b (H + 2) (H + 2 + c) : Int) = (b H (H + c) : Int) + (pcount (c / 2) : Int) := by
  sorry
/-! ## Companion definitions for Theorems `thm:compD` and `thm:compC-finite` -/
/-- The endpoint sign at a single complement `c` (Theorem `thm:compD`): `D(20, 20 + c) < 0` for
odd `c ≤ 19`, `D(c + 1, 2c + 1) < 0` for odd `21 ≤ c ≤ 663`, `D(c, 2c) ≥ 0` for even
`2 ≤ c ≤ 662`, and no condition (`True`) for `c = 0` or `c ≥ 664`, where the endpoint is proved
for every `c`. All `663` signs for `1 ≤ c ≤ 663` (and every `c : Nat`) are proved unconditionally
inside the Lean 4 kernel by `compD_endpoint` below (`CompDEndpoints.lean`). -/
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
/-! ## Near-band parity law (`thm:compD`): the universal part and the lifting -/
/-- `U(c + 1) ≥ 0`: the first-row counts satisfy `R_1(c) ≤ R_0(c + 1)`. -/
theorem Rrow_one_le_zero (c : Nat) : Rrow 1 c ≤ Rrow 0 (c + 1) := by
  sorry
/-- `U(2s + 1) ≤ p(s) + T(s)`, where `U(c) = R_0(c) − R_1(c − 1)`. -/
theorem Rrow_odd_excess_le (s : Nat) :
    Rrow 0 (2 * s + 1) ≤ Rrow 1 (2 * s) + pcount s + Tcount s := by
  sorry
/-- Odd endpoint for `c = 2s + 1 ≥ 665`: `D(2s + 2, 4s + 3) < 0`. -/
theorem compD_odd_endpoint (s : Nat) (hs : 332 ≤ s) :
    b (2 * s + 2) (4 * s + 3) < b (2 * s + 3) (4 * s + 3) := by
  sorry
/-- Even endpoint for `c = 2s ≥ 664`: `D(2s, 4s) ≥ 0`. -/
theorem compD_even_endpoint (s : Nat) (hs : 332 ≤ s) :
    b (2 * s + 1) (4 * s) ≤ b (2 * s) (4 * s) := by
  sorry
/-- Slope in `k` for odd `c ≤ k`: `D(k + 2, k + 2 + c) = D(k, k + c) − p((c − 1)/2)`. -/
theorem compD_odd_step (c k : Nat) (hc : c % 2 = 1) (hck : c ≤ k) : (b (k + 2) (k + 2 + c) : Int) - (b (k + 3) (k + 2 + c) : Int) =
      (b k (k + c) : Int) - (b (k + 1) (k + c) : Int) - (pcount (c / 2) : Int) := by
  sorry
/-- Slope in `k` for even `2 ≤ c ≤ k`: `D(k + 2, k + 2 + c) = D(k, k + c) + p(c/2)`. -/
theorem compD_even_step (c k : Nat) (hc : c % 2 = 0) (hc2 : 2 ≤ c) (hck : c ≤ k) : (b (k + 2) (k + 2 + c) : Int) - (b (k + 3) (k + 2 + c) : Int) =
      (b k (k + c) : Int) - (b (k + 1) (k + c) : Int) + (pcount (c / 2) : Int) := by
  sorry
/-- **Near-band parity law from the endpoint sign at `c`.** For every even `k ≥ 20` and
`1 ≤ c ≤ k`, the endpoint sign `CompDEndpointAt c` gives: `D(k, k + c) < 0` if and only if `c`
is odd. -/
theorem compD_of_endpoints (k c : Nat) (he : k % 2 = 0) (hk : 20 ≤ k) (hc : 1 ≤ c) (hck : c ≤ k) (hc_end : CompDEndpointAt c) :
    b k (k + c) < b (k + 1) (k + c) ↔ c % 2 = 1 := by
  sorry
/-- Even complements from the endpoint sign at `c`: `D(k, k + c) ≥ 0` for every even `k` and
even `2 ≤ c ≤ k` with `CompDEndpointAt c`. -/
theorem compD_even_of_endpoints (k c : Nat) (he : k % 2 = 0) (hc : c % 2 = 0) (hc2 : 2 ≤ c) (hck : c ≤ k) (hc_end : CompDEndpointAt c) :
    b (k + 1) (k + c) ≤ b k (k + c) := by
  sorry
/-- The unrestricted endpoint: `D(k, 2k − 1) < 0` for even `k = 2m + 2 ≥ 20` with the endpoint
sign `CompDEndpointAt (2m + 1)` (no condition for `m ≥ 332`). -/
theorem compD_diag_of_endpoints (m : Nat) (hm : 9 ≤ m) (hc_end : CompDEndpointAt (2 * m + 1)) :
    b (2 * m + 2) (4 * m + 3) < b (2 * m + 3) (4 * m + 3) := by
  sorry
/-! ## Odd-`k` negative sets (`thm:compC-finite`): the exact implications -/
/-- Every `q(n)` is positive. -/
theorem qodd_pos (n : Nat) : 0 < qodd n := by
  sorry
/-- Ratio-product monotonicity: `q(m − j)/q(m) ≤ q(n − j)/q(n)` whenever `j + 32 ≤ m ≤ n` and
`q` is log-concave at every `33 ≤ r < n` (Dong and Ji prove this for every `r ≥ 33`). -/
theorem qodd_ratio_mono (j m n : Nat) (hjm : j + 32 ≤ m) (hmn : m ≤ n) (hLC : ∀ r : Nat, 33 ≤ r → r < n → qodd (r - 1) * qodd (r + 1) ≤ qodd r * qodd r) :
    qodd (m - j) * qodd n ≤ qodd (n - j) * qodd m := by
  sorry
/-- Strict tail sign at `n ≥ M` for `k ≥ 1` and `J + 32 ≤ M`: the ratio floor
`C q(M) < Σ_{j ≤ J} q(M − j)`, log-concavity of `q` at every `33 ≤ r < n`, and the majorant
`2k(k + 1) D(k, n) ≤ C q(n) − Q_1(n)` at `n` give `D(k, n) < 0`. -/
theorem compC_tail_neg (k C M J n : Nat) (hk : 1 ≤ k) (hJM : J + 32 ≤ M) (hMn : M ≤ n) (hfloor : C * qodd M < qWindow M J) (hLC : ∀ r : Nat, 33 ≤ r → r < n → qodd (r - 1) * qodd (r + 1) ≤ qodd r * qodd r) (hmaj : 2 * (k : Int) * ((k : Int) + 1) * ((b k n : Int) - (b (k + 1) n : Int)) ≤
      (C : Int) * (qodd n : Int) - (Qsum n : Int)) :
    b k n < b (k + 1) n := by
  sorry
/-- The negative set at `n` for `k ≥ 1`, `J + 32 ≤ M`, and `N* ≤ M`: an exact classification on
the prefix `m < M`, the ratio floor `C q(M) < Σ_{j ≤ J} q(M − j)`, log-concavity of `q` at every
`33 ≤ r < n`, and the majorant at `n` (when `n ≥ M`) place `n` in
`Neg(k) = {k + c : c odd, 1 ≤ c ≤ c°} ∪ {n ≥ N*}` exactly when `D(k, n) < 0`. -/
theorem compC_neg_set (k C M J c0 Nstar n : Nat) (hk : 1 ≤ k) (hJM : J + 32 ≤ M) (hNM : Nstar ≤ M) (hfloor : C * qodd M < qWindow M J) (hLC : ∀ r : Nat, 33 ≤ r → r < n → qodd (r - 1) * qodd (r + 1) ≤ qodd r * qodd r) (hmaj : M ≤ n →
      2 * (k : Int) * ((k : Int) + 1) * ((b k n : Int) - (b (k + 1) n : Int)) ≤
        (C : Int) * (qodd n : Int) - (Qsum n : Int)) (hprefix : ∀ m : Nat, m < M →
      (b k m < b (k + 1) m ↔ ((k + 1 ≤ m ∧ m ≤ k + c0 ∧ (m - k) % 2 = 1) ∨ Nstar ≤ m))) :
    b k n < b (k + 1) n ↔ ((k + 1 ≤ n ∧ n ≤ k + c0 ∧ (n - k) % 2 = 1) ∨ Nstar ≤ n) := by
  sorry
/-- Soundness of the step-`h` tail certificate for `1 ≤ h ≤ B`: nonnegativity of `Δ_h^r a` on
`n ≥ B`, of `Δ_h^t a` for `1 ≤ t < r` on the boundary block `B − h ≤ n < B`, and of `a` on
`n < B` give `a(n) ≥ 0` for every `n`. -/
theorem nonneg_of_bdiff_cert (a : Nat → Int) (h r B : Nat) (hh : 1 ≤ h) (hB : h ≤ B) (htail : ∀ n : Nat, B ≤ n → 0 ≤ bdiffIter h r a n) (hbdry : ∀ t : Nat, 1 ≤ t → t < r → ∀ n : Nat, B - h ≤ n → n < B → 0 ≤ bdiffIter h t a n) (hpre : ∀ n : Nat, n < B → 0 ≤ a n) :
    ∀ n : Nat, 0 ≤ a n := by
  sorry
/-! ## Companion definitions: endpoint checker recurrences -/
/-! ## Recurrences of `compute_img01_gmp` -/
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
/-! ## Companion definitions: the finite `q`-Pochhammer symbol of the even grid

Placed with the checker recurrences so that `qpoch` shares the equation compiler's matcher with
`pArr` exactly as it does in the single-module `Challenge.lean`. -/
/-- Multiplication by `1 − x^a`. -/
def mulOneMinus (a : Nat) (f : Nat → Int) (n : Nat) : Int :=
  f n - if a ≤ n then f (n - a) else 0
/-- The finite `q`-Pochhammer symbol `(x^a; x)_d = Π_{i < d} (1 − x^{a + i})`. -/
def qpoch (a : Nat) : Nat → Nat → Int
  | 0 => unitSer
  | d + 1 => mulOneMinus (a + d) (qpoch a d)
/-! ## Companion definitions: the marked-row ratio and the majorant convolution -/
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
/-! ## Companion definitions: the even-grid collapse (Theorem `thm:compC-asymp`) -/
/-- The even-grid arm sum `[Q^n] Q^d G_{l,d}(Q) Σ_{v ≥ 0} Q^{(v+1)(l+1)} (Q^{v+1}; Q)_d`. -/
def gridArm (l d n : Nat) : Int :=
  ((List.range (n + 1)).map (fun v =>
    if d + (v + 1) * (l + 1) ≤ n then
      conv (boxCount l d) (qpoch (v + 1) d) (n - d - (v + 1) * (l + 1))
    else 0)).sum
/-- The reference arm `[Q^n] Q^{h'}/(1 − Q^{h'})` with `h' = l + d + 1`. -/
def gridRef (l d n : Nat) : Int := if 1 ≤ n ∧ n % (l + d + 1) = 0 then 1 else 0
/-! ## Companion definitions: the Laurent coefficients (Equation `eq:laurent`) -/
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
/-! ## Companion definitions: the crossing algebra (Theorem `thm:compC-asymp`) -/
/-- The model function `F_k(y) = 1 − y − (k/2 + 1/6)/(K y) − c/K` with `K = k(k + 1)`, in any
field; the theorem uses `c = 3/π²` in `ℝ`. -/
def Fk {α : Type} [Lean.Grind.Field α] (k c y : α) : α :=
  1 - y - (k / 2 + 1 / 6) / (k * (k + 1) * y) - c / (k * (k + 1))
/-- The second-order root approximation `y_2(k) = 1 − 1/(2k) + (1/12 − c)/k²`. -/
def y2 {α : Type} [Lean.Grind.Field α] (k c : α) : α := 1 - 1 / (2 * k) + (1 / 12 - c) / (k * k)
/-- `p_arr` after the passes for the parts `1, …, m` holds `p(s)` at every `s ≤ m`. -/
theorem pArr_eq (m s : Nat) (hs : s ≤ m) : pArr m s = (pcount s : Int) := by
  sorry
/-- `alt_arr(s) = Σ_{ν ⊢ s} (−1)^{ℓ(ν)} = p(s) − 2(T(s) − 2F(s))`. -/
theorem altArr_eq (s : Nat) :
    altArr s s = (pcount s : Int) - 2 * ((Tcount s : Int) - 2 * (Fcount s : Int)) := by
  sorry
/-- `O(s) = T(s) − 2F(s)`, the number of partitions of `s` with an odd number of parts. -/
theorem oArr_eq (s : Nat) : oArr s = (Tcount s : Int) - 2 * (Fcount s : Int) := by
  sorry
/-- `L(s) = Σ_{j=1}^{s} τ(j) p(s − j) = T(s)`. -/
theorem lArr_eq (s : Nat) : lArr s = (Tcount s : Int) := by
  sorry
/-- `C_arr(c) = Σ_{2s < c} p(s) d_odd(c − 2s)` is the first-column count `C(c)`. -/
theorem cArr_eq (c : Nat) : cArr c = (Ccount c : Int) := by
  sorry
/-- `R0_arr`, `R1_arr` are the first-row counts `R_ε(c)`. -/
theorem rArr_eq (ε c : Nat) (hε : ε ≤ 1) : rArr ε c = (Rrow ε c : Int) := by
  sorry
/-- `img01_eval(H, c) = b(H, H + c)` for `H ≥ max(c, 1)`. -/
theorem img01_eq (H c : Nat) (hH : max c 1 ≤ H) : img01 H c = (b H (H + c) : Int) := by
  sorry
/-- The Boolean endpoint check at `c` is the endpoint sign `CompDEndpointAt c`. -/
theorem endpointCheck_iff (c : Nat) : endpointCheck c = true ↔ CompDEndpointAt c := by
  sorry
/-- The endpoint signs for `c ≤ 19`, by kernel evaluation of the recurrences. -/
theorem compD_endpoint_le19 (c : Nat) (hc : c ≤ 19) : CompDEndpointAt c := by
  sorry
/-- The marked-row identity `b(H, n) = Σ_{i ≤ n} q(i) R_H(n − i)` (Equation `eq:marked-row`),
for every `H ≥ 1`. -/
theorem b_eq_conv_ratio (H n : Nat) (hH : 1 ≤ H) :
    (b H n : Int) = conv (fun m => (qodd m : Int)) (ratio H) n := by
  sorry
/-- `P = (P/T) T`: `q(n) = Σ_{i ≤ n} q_{≥11}(i) [x^{n−i}] T(x)`, where `q_{≥11}` counts the
partitions into odd parts at least `11`. -/
theorem qodd_eq_conv_qBig (n : Nat) :
    (qodd n : Int) = conv (fun m => (qBig m : Int)) tFive n := by
  sorry
/-- The convolution `(P/T) G = P V_k` for `k ≥ 1`, coefficient by coefficient:
`Σ_{i ≤ n} q_{≥11}(i) G(n − i) = C q(n) − Q_1(n) − 2k(k + 1) D(k, n)`. -/
theorem conv_qBig_Gmaj (k C n : Nat) (hk : 1 ≤ k) :
    conv (fun m => (qBig m : Int)) (Gmaj k C) n =
      (C : Int) * (qodd n : Int) - (Qsum n : Int) -
        2 * (k : Int) * ((k : Int) + 1) * ((b k n : Int) - (b (k + 1) n : Int)) := by
  sorry
/-- The majorant `2k(k + 1) D(k, n) ≤ C q(n) − Q_1(n)` for `k ≥ 1`, from nonnegativity of the
certified series `G = T V_k` at every `m ≤ n`. -/
theorem compC_maj_of_Gmaj (k C n : Nat) (hk : 1 ≤ k) (hG : ∀ m : Nat, m ≤ n → 0 ≤ Gmaj k C m) :
    2 * (k : Int) * ((k : Int) + 1) * ((b k n : Int) - (b (k + 1) n : Int)) ≤
      (C : Int) * (qodd n : Int) - (Qsum n : Int) := by
  sorry
/-- Beta-type cancellation behind the Laurent coefficients:
`Σ_{r ≤ d} (−1)^r C(h + d, d) C(d, r)/(h + 1 + r) = 1/(h + d + 1)`. -/
theorem beta_sum (h d : Nat) : ((List.range (d + 1)).map (fun r => (if r % 2 = 0 then (1 : Rat) else -1) *
      ((binom (h + d) d : Nat) : Rat) * ((binom d r : Nat) : Rat) / ((h + 1 + r : Nat) : Rat))).sum =
      1 / ((h + d + 1 : Nat) : Rat) := by
  sorry
/-- The `d`-th finite difference kills powers of degree below `d`:
`Σ_{r ≤ d} (−1)^r C(d, r) r^j = 0` for `j < d`. -/
theorem alt_binom_pow (d j : Nat) (hj : j < d) : ((List.range (d + 1)).map (fun r => (if r % 2 = 0 then (1 : Int) else -1) *
      (binom d r : Int) * (r : Int) ^ j)).sum = 0 := by
  sorry
/-- Even-grid collapse: `Q^d G_{l,d}(Q) Σ_{v ≥ 0} Q^{(v+1)(l+1)} (Q^{v+1}; Q)_d` equals
`Q^{h'}/(1 − Q^{h'})` with `h' = l + d + 1`, coefficient by coefficient. -/
theorem grid_collapse (l d n : Nat) : gridArm l d n = gridRef l d n := by
  sorry
/-- `A_k − A_{k+1} = D_a = (−1)^k/(2k(k + 1))` for `k ≥ 1`. -/
theorem laurent_Da (k : Nat) (hk : 1 ≤ k) :
    laurentA k - laurentA (k + 1) = eqDa (if k % 2 = 0 then (1 : Rat) else -1) (k : Rat) := by
  sorry
/-- `e_k − e_{k+1} = D_e = 1/2 − D_a/2` for `k ≥ 1`. -/
theorem laurent_De (k : Nat) (hk : 1 ≤ k) :
    laurentE k - laurentE (k + 1) = eqDe (if k % 2 = 0 then (1 : Rat) else -1) (k : Rat) := by
  sorry
/-- `f_k − f_{k+1} = D_f = −k/4 − (3 + (−1)^k)/24 − D_a/12` for `k ≥ 1`. -/
theorem laurent_Df (k : Nat) (hk : 1 ≤ k) :
    laurentF k - laurentF (k + 1) = eqDf (if k % 2 = 0 then (1 : Rat) else -1) (k : Rat) := by
  sorry
/-- `K y F_k(y) = −(K y² − (K − c) y + k/2 + 1/6)` with `K = k(k + 1)`, for `k > 0` and
`y ≠ 0`. -/
theorem Fk_quadratic {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (k c y : α) (hk : 0 < k) (hy : y ≠ 0) :
    k * (k + 1) * y * Fk k c y = -(k * (k + 1) * y * y - (k * (k + 1) - c) * y + (k / 2 + 1 / 6)) := by
  sorry
/-- `F_k(1/2) > 0` for `k ≥ 3` and `0 ≤ c ≤ 1`. -/
theorem Fk_half_pos {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α]
    (k c : α) (hk : 3 ≤ k) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : 0 < Fk k c (1 / 2) := by
  sorry
/-- `F_k` decreases with slope at most `−1/2` on `[1/2, ∞)` for `k ≥ 4`. -/
theorem Fk_slope {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (k c y y' : α) (hk : 4 ≤ k) (hy : 1 / 2 ≤ y) (hyy : y ≤ y') :
    (y' - y) / 2 ≤ Fk k c y - Fk k c y' := by
  sorry
/-- The exact residual of the second-order approximation for `k ≥ 2` and `0 ≤ c ≤ 1`:
`144 k³ K y₂ F_k(y₂) = −((36 − 72c)k² + (132c − 11)k + 144c² − 24c + 1)`. -/
theorem Fk_y2 {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (k c : α) (hk : 2 ≤ k) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    144 * (k * k * k) * (k * (k + 1)) * y2 k c * Fk k c (y2 k c) =
      -((36 - 72 * c) * (k * k) + (132 * c - 11) * k + (144 * c * c - 24 * c + 1)) := by
  sorry
/-- `|F_k(y₂)| ≤ 1/k³` for `k ≥ 5` and `0 ≤ c ≤ 1`. -/
theorem Fk_y2_small {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (k c : α) (hk : 5 ≤ k) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    -1 / (k * k * k) ≤ Fk k c (y2 k c) ∧ Fk k c (y2 k c) ≤ 1 / (k * k * k) := by
  sorry
/-- Every root `y ≥ 1/2` of `F_k` lies within `2/k³` of `y₂(k)` for `k ≥ 5` and `0 ≤ c ≤ 1`. -/
theorem root_near_y2 {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (k c y : α) (hk : 5 ≤ k) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hy : 1 / 2 ≤ y) (h0 : Fk k c y = 0) :
    y2 k c - 2 / (k * k * k) ≤ y ∧ y ≤ y2 k c + 2 / (k * k * k) := by
  sorry
/-- For `k > 0`, `((k + 1)/k) y₂²` expanded in powers of `1/k`; its `1/k²` coefficient is
`−(7/12 + 2c)` (with `c = 3/π²`, `−(7/12 + 6/π²)`). -/
theorem nstar_coeff {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (k c : α) (hk : 0 < k) : (k + 1) / k * (y2 k c * y2 k c) = 1 - (7 / 12 + 2 * c) / (k * k) + (1 / 3 - c) / (k * k * k) +
      (c * c + 5 * c / 6 - 11 / 144) / (k * k * k * k) + (c * c - c / 6 + 1 / 144) / (k * k * k * k * k) := by
  sorry
/-- The crossing identity for `k > 0` and `y ≠ 0`: with `s = −1`,
`2(D_a (K y + 1/2 + c) + D_e + D_f/(K y))` equals `F_k(y) + 1/(12 K² y)`. -/
theorem crossing_main {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (k c y : α) (hk : 0 < k) (hy : y ≠ 0) :
    2 * (eqDa (-1) k * (k * (k + 1) * y + 1 / 2 + c) + eqDe (-1) k + eqDf (-1) k / (k * (k + 1) * y)) =
      Fk k c y + 1 / (12 * (k * (k + 1)) * (k * (k + 1)) * y) := by
  sorry
/-! ## Companion definitions: periodic-residue tail -/
/-! ## The periodic-residue tail of the majorant certificate -/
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
/-! ## Periodic-residue tail of the majorant certificate (`thm:compC-finite`) -/
/-- The certified series of the step-`315` certificate is the case `u = 5` of `G_u = T_u V_k`:
`Gser 5 = Gmaj`, so the theorems below at `(u, h) = (5, 315)` are about the series `G`. -/
theorem Gser_five : Gser 5 = Gmaj := by
  sorry
/-- The decomposition of the certified series: for `u ≥ 1` and `h ≥ 1` divisible by
`1, 3, …, 2u − 1`, `Δ_h^{u−1} G_u = C B_{u,h}/(1 − x^h) + Σ_s B_{u,h} ρ_s/((1 − x^s)(1 − x^h))`,
coefficient by coefficient, at every `n`. -/
theorem tail_decomp (u h k C n : Nat) (hu : 1 ≤ u) (hh : 1 ≤ h) (hdiv : ∀ t : Nat, t < u → h % (2 * t + 1) = 0) :
    bdiffIter h (u - 1) (Gser u k C) n =
      (C : Int) * divX h (tailPoly u h) n + tailCompSum u h k n := by
  sorry
/-- The residue form of the tail: for `u ≥ 1`, `h ≥ 1` divisible by `1, 3, …, 2u − 1`,
`B ≥ u h + deg ρ`, and all `i`, `j`,
`P_h Δ_h^{u−1} G_u(B + i + jh) = P_h C [x^{B+i}] B_{u,h}/(1 − x^h) + Σ_s φ_{s,i}(j mod p_s) + j σ_i`;
the first term does not depend on `j`, and each `φ_{s,i}` enters only through `j mod p_s`. -/
theorem tail_residue (u h k C B i j : Nat) (hu : 1 ≤ u) (hh : 1 ≤ h) (hdiv : ∀ t : Nat, t < u → h % (2 * t + 1) = 0) (hB : u * h + tailNumDeg k ≤ B) : (tailScale h k : Int) * bdiffIter h (u - 1) (Gser u k C) (B + i + h * j) =
      (tailScale h k : Int) * (C : Int) * divX h (tailPoly u h) (B + i) +
        tailPhiSum u h k B i j + (j : Int) * tailSlope u h k B i := by
  sorry
/-- The decomposition for the certified series `G = T V_k` itself at `h = 315`:
`Δ_315^4 G = C B/(1 − x^315) + Σ_s B ρ_s/((1 − x^s)(1 − x^315))`, coefficient by coefficient. -/
theorem tail_decomp_Gmaj (k C n : Nat) :
    bdiffIter 315 4 (Gmaj k C) n =
      (C : Int) * divX 315 (tailPoly 5 315) n + tailCompSum 5 315 k n := by
  sorry
/-- The residue form for `G = T V_k` itself at `h = 315`, for `B ≥ 5 · 315 + deg ρ`:
`P Δ_315^4 G(B + i + 315 j) = P C [x^{B+i}] B/(1 − x^315) + Σ_s φ_{s,i}(j mod p_s) + j σ_i`. -/
theorem tail_residue_Gmaj (k C B i j : Nat) (hB : 5 * 315 + tailNumDeg k ≤ B) : (tailScale 315 k : Int) * bdiffIter 315 4 (Gmaj k C) (B + i + 315 * j) =
      (tailScale 315 k : Int) * (C : Int) * divX 315 (tailPoly 5 315) (B + i) +
        tailPhiSum 5 315 k B i j + (j : Int) * tailSlope 5 315 k B i := by
  sorry
/-- **Periodic-residue tail (`htail`).** For `u ≥ 1`, `h ≥ 1` divisible by `1, 3, …, 2u − 1`, and
`B ≥ u h + deg ρ`, if every residue `0 ≤ i < h` has zero total slope and a nonnegative certified
lower bound, then `Δ_h^{u−1} G_u(n) ≥ 0` for every `n ≥ B`. -/
theorem htail_of_tail_checks (u h k C B : Nat) (hu : 1 ≤ u) (hh : 1 ≤ h) (hdiv : ∀ t : Nat, t < u → h % (2 * t + 1) = 0) (hB : u * h + tailNumDeg k ≤ B) (hslope : ∀ i : Nat, i < h → tailSlope u h k B i = 0) (hmin : ∀ i : Nat, i < h → 0 ≤ tailMin u h k C B i) :
    ∀ n : Nat, B ≤ n → 0 ≤ bdiffIter h (u - 1) (Gser u k C) n := by
  sorry
/-- For `u ≥ 1`, `h ≥ 1` divisible by `1, 3, …, 2u − 1`, and `B ≥ u h + deg ρ`, the finite
residue checks, the boundary block `B − h ≤ m < B` of the differences of orders `1 ≤ t < u − 1`,
and the prefix `m < B` give `[x^n] G_u ≥ 0` for every `n`. -/
theorem Gser_nonneg_of_tail_checks (u h k C B : Nat) (hu : 1 ≤ u) (hh : 1 ≤ h) (hdiv : ∀ t : Nat, t < u → h % (2 * t + 1) = 0) (hB : u * h + tailNumDeg k ≤ B) (hslope : ∀ i : Nat, i < h → tailSlope u h k B i = 0) (hmin : ∀ i : Nat, i < h → 0 ≤ tailMin u h k C B i) (hbdry : ∀ t : Nat, 1 ≤ t → t < u - 1 → ∀ m : Nat, B - h ≤ m → m < B →
      0 ≤ bdiffIter h t (Gser u k C) m) (hpre : ∀ m : Nat, m < B → 0 ≤ Gser u k C m) :
    ∀ n : Nat, 0 ≤ Gser u k C n := by
  sorry
/-- **The majorant from the finite checks.** For `u ≥ 1`, `h ≥ 1` divisible by `1, 3, …, 2u − 1`,
`k ≥ 1`, and `B ≥ u h + deg ρ`, the finite residue checks, the boundary block, and the prefix of
`G_u` give `2k(k + 1) D(k, n) ≤ C q(n) − Q_1(n)` at every `n`. -/
theorem compC_maj_of_tail_checks (u h k C B n : Nat) (hu : 1 ≤ u) (hh : 1 ≤ h) (hdiv : ∀ t : Nat, t < u → h % (2 * t + 1) = 0) (hk : 1 ≤ k) (hB : u * h + tailNumDeg k ≤ B) (hslope : ∀ i : Nat, i < h → tailSlope u h k B i = 0) (hmin : ∀ i : Nat, i < h → 0 ≤ tailMin u h k C B i) (hbdry : ∀ t : Nat, 1 ≤ t → t < u - 1 → ∀ m : Nat, B - h ≤ m → m < B →
      0 ≤ bdiffIter h t (Gser u k C) m) (hpre : ∀ m : Nat, m < B → 0 ≤ Gser u k C m) :
    2 * (k : Int) * ((k : Int) + 1) * ((b k n : Int) - (b (k + 1) n : Int)) ≤
      (C : Int) * (qodd n : Int) - (Qsum n : Int) := by
  sorry
/-! ## Unconditional Near-Band Parity Law (`thm:compD`) -/
/-- Every endpoint sign of Theorem `thm:compD` holds unconditionally in the kernel. -/
theorem compD_endpoint (c : Nat) : CompDEndpointAt c := by
  sorry
/-- **Unconditional Near-Band Parity Law (Theorem `thm:compD`).**
For every even `k ≥ 20` and `1 ≤ c ≤ k`, `b(k, k + c) < b(k + 1, k + c)` if and only if `c` is odd. -/
theorem compD (k c : Nat) (he : k % 2 = 0) (hk : 20 ≤ k) (hc : 1 ≤ c) (hck : c ≤ k) :
    b k (k + c) < b (k + 1) (k + c) ↔ c % 2 = 1 := by
  sorry
/-- **Unconditional Even-Complement Dominance (Theorem `thm:compD`).**
For every even `k` and even `2 ≤ c ≤ k`, `b(k + 1, k + c) ≤ b(k, k + c)`. -/
theorem compD_even (k c : Nat) (he : k % 2 = 0) (hc : c % 2 = 0) (hc2 : 2 ≤ c) (hck : c ≤ k) :
    b (k + 1) (k + c) ≤ b k (k + c) := by
  sorry
/-- **Unconditional Diagonal Failure (Theorem `thm:compD`).**
For every `m ≥ 9` (`k = 2m + 2 ≥ 20`), `b(2m + 2, 4m + 3) < b(2m + 3, 4m + 3)`. -/
theorem compD_diag (m : Nat) (hm : 9 ≤ m) :
    b (2 * m + 2) (4 * m + 3) < b (2 * m + 3) (4 * m + 3) := by
  sorry
/-! ## Unconditional Uniform Odd-`k` Crossing Asymptotic (`thm:compC-asymp`) -/
/-- Normalized crossing coordinate `y_n = √(12 n / π²) / (k(k + 1))`. -/
noncomputable def crossingY (k n : Nat) : ℝ :=
  Real.sqrt (12 * (n : ℝ) / Real.pi ^ 2) / ((k : ℝ) * ((k : ℝ) + 1))
/-- Model function `F_k(y) = 1 − y − (k/2 + 1/6)/(k(k+1)y) − 3/(π² k(k+1))` over `ℝ`. -/
noncomputable def FkReal (k : Nat) (y : ℝ) : ℝ :=
  1 - y - ((k : ℝ) / 2 + 1 / 6) / ((k : ℝ) * ((k : ℝ) + 1) * y) -
    3 / (Real.pi ^ 2 * ((k : ℝ) * ((k : ℝ) + 1)))
/-- For every `k ≥ 5`, `FkReal k y = 0` has a unique root `y₀ ∈ [1/2, ∞)`, and `1/2 ≤ y₀ ≤ 1`. -/
theorem FkReal_unique_root (k : Nat) (hk : 5 ≤ k) :
    ∃ y0 : ℝ, (1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ 1 ∧ FkReal k y0 = 0 ∧
      ∀ y : ℝ, (1 / 2 : ℝ) ≤ y → FkReal k y = 0 → y = y0 := by
  sorry
/-- **Theorem `thm:compC-asymp` (Uniform Odd-`k` Crossing Asymptotic)**: unconditional pure-kernel
proof via saddle-point analysis of `R_k(q) - R_{k+1}(q)` and the root-localization transfer. -/
theorem compC_asymp :
    ∃ (k0 : Nat) (C_W C_N : ℝ), 5 ≤ k0 ∧ 0 < C_W ∧ 0 < C_N ∧
      ∀ (k : Nat), k % 2 = 1 → k0 ≤ k →
        ∃ (y0 : ℝ),
          ((1 / 2 : ℝ) ≤ y0 ∧ y0 ≤ 1 ∧ FkReal k y0 = 0 ∧
            ∀ y : ℝ, (1 / 2 : ℝ) ≤ y → FkReal k y = 0 → y = y0) ∧
          (∀ n : Nat, (1 / 2 : ℝ) ≤ crossingY k n →
            crossingY k n < y0 - C_W / (k : ℝ) ^ 3 → b (k + 1) n < b k n) ∧
          (∀ n : Nat, y0 + C_W / (k : ℝ) ^ 3 < crossingY k n →
            b k n < b (k + 1) n) ∧
          ∃ (Nstar : Nat),
            1 ≤ Nstar ∧
            b (k + 1) (Nstar - 1) ≤ b k (Nstar - 1) ∧
            (∀ n : Nat, Nstar ≤ n → b k n < b (k + 1) n) ∧
            crossingY k (Nstar - 1) ≤ y0 + C_W / (k : ℝ) ^ 3 ∧
            y0 - C_W / (k : ℝ) ^ 3 ≤ crossingY k Nstar ∧
            |(Nstar : ℝ) / ((Real.pi ^ 2 / 12) * (k : ℝ) ^ 3 * ((k : ℝ) + 1)) -
              (1 - (7 / 12 + 6 / Real.pi ^ 2) / (k : ℝ) ^ 2)| ≤ C_N / (k : ℝ) ^ 3 := by
  sorry
end OddPartHooksQuZangConjectureFails.Spec
