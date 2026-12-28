/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.SpecDefs
public import OddPartHooksQuZangConjectureFails.Defs
public import OddPartHooksQuZangConjectureFails.Basic
public import OddPartHooksQuZangConjectureFails.CompBDefs
public import OddPartHooksQuZangConjectureFails.OutsideLemma
public import OddPartHooksQuZangConjectureFails.CompDArith
public import OddPartHooksQuZangConjectureFails.CompB
public import OddPartHooksQuZangConjectureFails.CompD

/-!
# Exact frozen `Spec` namespace theorem exports (`OddPartHooksQuZangConjectureFails.SpecExport`)

Exports the first 37 frozen theorems of `Challenge.lean` (`witness` through
`compD_diag_of_endpoints`) under `OddPartHooksQuZangConjectureFails.Spec`, statement for statement,
delegating to the pure-kernel proofs in `Basic.lean`, `OutsideLemma.lean`, `CompDArith.lean`,
`CompB.lean`, `CompDRow.lean` and `CompD.lean`.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.Spec

private lemma gen_eq : ∀ f n m, gen f n m = OddPartHooksQuZangConjectureFails.gen f n m
  | f, 0, _ => by cases f <;> rfl
  | 0, _ + 1, _ => rfl
  | f + 1, n + 1, m => by
    unfold gen OddPartHooksQuZangConjectureFails.gen
    congr 1
    funext a
    rw [gen_eq f (n + 1 - a) a]

private lemma oddParts_eq (n : Nat) :
    oddParts n = OddPartHooksQuZangConjectureFails.oddParts n :=
  gen_eq n n n

private lemma b_eq (k n : Nat) : b k n = OddPartHooksQuZangConjectureFails.b k n := by
  unfold b OddPartHooksQuZangConjectureFails.b
  rw [oddParts_eq]
  rfl

private lemma Conjecture17_eq : Conjecture17 = OddPartHooksQuZangConjectureFails.Conjecture17 := by
  unfold Conjecture17 OddPartHooksQuZangConjectureFails.Conjecture17
  have hb : b = OddPartHooksQuZangConjectureFails.b := by
    funext k n; exact b_eq k n
  rw [hb]

private lemma cmax_eq (k : Nat) : cmax k = OddPartHooksQuZangConjectureFails.cmax k := by
  unfold cmax OddPartHooksQuZangConjectureFails.cmax
  split <;> split <;> simp_all

/-- **(i)** The witness: `b(10, 13) = 5 < 6 = b(11, 13)`. -/
theorem witness : b 10 13 = 5 ∧ b 11 13 = 6 := by
  rw [b_eq, b_eq]
  exact OddPartHooksQuZangConjectureFails.witness

/-- **(ii)** The line `n = k + 3`: for every `k ≥ 3`, `b(k, k + 3) = 5` and
`b(k + 1, k + 3) = ⌊(k + 3)/2⌋`. -/
theorem line (k : Nat) (hk : 3 ≤ k) : b k (k + 3) = 5 ∧ b (k + 1) (k + 3) = (k + 3) / 2 := by
  rw [b_eq, b_eq]
  exact OddPartHooksQuZangConjectureFails.line k hk

/-- **(ii), consequence** The inequality fails at `n = k + 3` for every even `k ≥ 10`. -/
theorem fails_at_line (k : Nat) (he : k % 2 = 0) (hk : 10 ≤ k) :
    b k (k + 3) < b (k + 1) (k + 3) := by
  rw [b_eq, b_eq]
  exact OddPartHooksQuZangConjectureFails.fails_at_line k he hk

/-- Conjecture 1.7 is false. -/
theorem conjecture17_false : ¬ Conjecture17 := by
  rw [Conjecture17_eq]
  exact OddPartHooksQuZangConjectureFails.conjecture17_false

/-- **(iii)** `n = 13` is the least failure over all even `k ≥ 8` with `n ≠ k + 1`. -/
theorem least_failure (k n : Nat) (he : k % 2 = 0) (hk : 8 ≤ k) (hn : n ≠ k + 1)
    (hfail : b k n < b (k + 1) n) : 13 ≤ n := by
  rw [b_eq, b_eq] at hfail
  exact OddPartHooksQuZangConjectureFails.least_failure k n he hk hn hfail

/-- **(iv), k = 8** The conjecture holds at `k = 8` for every `n ≠ 9`. -/
theorem k_eight (n : Nat) (hn : n ≠ 9) : b 9 n ≤ b 8 n := by
  rw [b_eq, b_eq]
  exact OddPartHooksQuZangConjectureFails.k_eight n hn

/-- **(iv), bands** For every even `8 ≤ k ≤ 60` and every `n ≠ k + 1`, the inequality fails
exactly at `n = k + c` with `c` odd and `3 ≤ c ≤ c_max(k)`. -/
theorem bands (k n : Nat) (he : k % 2 = 0) (hk₁ : 8 ≤ k) (hk₂ : k ≤ 60) (hn : n ≠ k + 1) :
    b k n < b (k + 1) n ↔ (k + 3 ≤ n ∧ (n - k) % 2 = 1 ∧ n - k ≤ cmax k) := by
  rw [b_eq, b_eq, cmax_eq]
  exact OddPartHooksQuZangConjectureFails.bands k n he hk₁ hk₂ hn


/-! ## Bridges for the Draft 2 companion definitions -/

private lemma conj_eq : conj = OddPartHooksQuZangConjectureFails.conj := rfl

private lemma hook_eq : hook = OddPartHooksQuZangConjectureFails.hook := rfl

private lemma cells_eq : cells = OddPartHooksQuZangConjectureFails.cells := rfl

private lemma partsGen_eq : ∀ f n m, partsGen f n m = OddPartHooksQuZangConjectureFails.partsGen f n m
  | f, 0, _ => by cases f <;> rfl
  | 0, _ + 1, _ => rfl
  | f + 1, n + 1, m => by
    unfold partsGen OddPartHooksQuZangConjectureFails.partsGen
    congr 1
    funext a
    rw [partsGen_eq f (n + 1 - a) a]

private lemma allParts_eq : allParts = OddPartHooksQuZangConjectureFails.allParts := by
  funext s
  exact partsGen_eq s s s

private lemma pcount_eq : pcount = OddPartHooksQuZangConjectureFails.pcount := by
  funext s
  unfold pcount OddPartHooksQuZangConjectureFails.pcount
  rw [allParts_eq]

private lemma Tcount_eq : Tcount = OddPartHooksQuZangConjectureFails.Tcount := by
  funext s
  unfold Tcount OddPartHooksQuZangConjectureFails.Tcount
  rw [allParts_eq]

private lemma Ccount_eq : Ccount = OddPartHooksQuZangConjectureFails.Ccount := by
  funext c
  unfold Ccount OddPartHooksQuZangConjectureFails.Ccount
  rw [allParts_eq]
  rfl

private lemma Fcount_eq : Fcount = OddPartHooksQuZangConjectureFails.Fcount := by
  funext s
  unfold Fcount OddPartHooksQuZangConjectureFails.Fcount
  rw [allParts_eq]

private lemma Plin_eq : Plin = OddPartHooksQuZangConjectureFails.Plin := by
  funext H c
  unfold Plin OddPartHooksQuZangConjectureFails.Plin
  rw [allParts_eq]

private lemma Rrow_eq : Rrow = OddPartHooksQuZangConjectureFails.Rrow := by
  funext ε c
  unfold Rrow OddPartHooksQuZangConjectureFails.Rrow
  rw [allParts_eq]

private lemma Ccol_eq : Ccol = OddPartHooksQuZangConjectureFails.Ccol := by
  funext c
  unfold Ccol OddPartHooksQuZangConjectureFails.Ccol
  rw [allParts_eq]

private lemma tauL_eq : tauL = OddPartHooksQuZangConjectureFails.CompDArith.tauL := rfl

private lemma sigmaL_eq : sigmaL = OddPartHooksQuZangConjectureFails.CompDArith.sigmaL := rfl

/-! ## Outside-Cell Lemma (`lem:outside`) -/

/-- Lemma (a), corner `(1, 1)`: the complement is `Σ_{r ≥ 2} (λ_r − 1)` and is even. -/
theorem outside_corner {n : Nat} {l : List Nat} (hl : l ∈ oddParts n) (hc : (1, 1) ∈ cells l) :
    n - hook l 1 1 = cornerRest l ∧ (n - hook l 1 1) % 2 = 0 := by
  rw [oddParts_eq] at hl
  rw [cells_eq] at hc
  rw [hook_eq]
  exact OddPartHooksQuZangConjectureFails.OutsideLemma.outside_corner hl hc

/-- Lemma (b), first row `(1, j)`, `j ≥ 2`. -/
theorem outside_first_row {n : Nat} {l : List Nat} {j : Nat} (hl : l ∈ oddParts n)
    (hc : (1, j) ∈ cells l) (hj : 2 ≤ j) :
    n - hook l 1 j = rowRest l j ∧
      ∀ a ∈ l.drop 1, 1 ≤ a - if j ≤ a then 1 else 0 := by
  rw [oddParts_eq] at hl
  rw [cells_eq] at hc
  rw [hook_eq]
  exact OddPartHooksQuZangConjectureFails.OutsideLemma.outside_first_row hl hc hj

/-- Lemma (c), first column `(i, 1)`, `i ≥ 2`. -/
theorem outside_first_col {n : Nat} {l : List Nat} {i : Nat} (hl : l ∈ oddParts n)
    (hc : (i, 1) ∈ cells l) (hi : 2 ≤ i) :
    n - hook l i 1 = colRest l i := by
  rw [oddParts_eq] at hl
  rw [cells_eq] at hc
  rw [hook_eq]
  exact OddPartHooksQuZangConjectureFails.OutsideLemma.outside_first_col hl hc hi

/-- Lemma (d), interior `(i, j)`, `i, j ≥ 2`. -/
theorem outside_interior {n : Nat} {l : List Nat} {i j : Nat} (hl : l ∈ oddParts n)
    (hc : (i, j) ∈ cells l) (hi : 2 ≤ i) (hj : 2 ≤ j) :
    l.getD (i - 1) 0 + (conj l j - i + 1) * (j - 1) ≤ n - hook l i j ∧
      hook l i j + 2 ≤ n - hook l i j ∧ 4 ≤ n - hook l i j := by
  rw [oddParts_eq] at hl
  rw [cells_eq] at hc
  rw [hook_eq, conj_eq]
  exact OddPartHooksQuZangConjectureFails.OutsideLemma.outside_interior hl hc hi hj

/-! ## Exact threshold on the line and uniqueness at `n = 13` -/

/-- On the line `n = k + 3` (`k ≥ 3`), `b(k, n) < b(k + 1, n)` exactly when `k ≥ 9`. -/
theorem fails_at_line_iff (k : Nat) (hk : 3 ≤ k) :
    b k (k + 3) < b (k + 1) (k + 3) ↔ 9 ≤ k := by
  rw [b_eq, b_eq]
  exact OddPartHooksQuZangConjectureFails.OutsideLemma.fails_at_line_iff k hk

/-- At `n = 13`, the only even `k ≥ 8` with `13 ≠ k + 1` and `b(k, 13) < b(k + 1, 13)` is
`k = 10`. -/
theorem least_failure_unique (k : Nat) (he : k % 2 = 0) (hk : 8 ≤ k) (hn : 13 ≠ k + 1)
    (hfail : b k 13 < b (k + 1) 13) : k = 10 := by
  rw [b_eq, b_eq] at hfail
  exact OddPartHooksQuZangConjectureFails.OutsideLemma.least_failure_unique k he hk hn hfail

/-! ## Divisor cutoff (`lem:divisor`) and the first-column bound -/

/-- `8 τ(j) ≤ σ(j)` for every `j ≥ 64`. -/
theorem tau_sigma_tail (j : Nat) (hj : 64 ≤ j) : 8 * tauL j ≤ sigmaL j := by
  rw [tauL_eq, sigmaL_eq]
  exact OddPartHooksQuZangConjectureFails.CompDArith.tau_sigma_tail j hj

/-- The positive values of `8 τ(j) − σ(j)` over `1 ≤ j ≤ 63` sum to `199`. -/
theorem tau_sigma_head : tauSigmaExcess 63 = 199 := by
  unfold tauSigmaExcess
  rw [tauL_eq, sigmaL_eq]
  exact OddPartHooksQuZangConjectureFails.CompDArith.tau_sigma_head

/-- The partition function is nondecreasing. -/
theorem pcount_mono {s t : Nat} (h : s ≤ t) : pcount s ≤ pcount t := by
  rw [pcount_eq]
  exact OddPartHooksQuZangConjectureFails.CompDArith.pcount_mono h

/-- `T(s) = Σ_{j=1}^{s} τ(j) p(s − j)`. -/
theorem Tcount_eq_sum_tau (s : Nat) :
    Tcount s = tauConv s := by
  unfold tauConv
  rw [Tcount_eq, tauL_eq, pcount_eq]
  exact OddPartHooksQuZangConjectureFails.CompDArith.Tcount_eq_sum_tau s

/-- `s p(s) = Σ_{j=1}^{s} σ(j) p(s − j)`. -/
theorem mul_pcount_eq_sum_sigma (s : Nat) :
    s * pcount s = sigmaConv s := by
  unfold sigmaConv
  rw [sigmaL_eq, pcount_eq]
  exact OddPartHooksQuZangConjectureFails.CompDArith.mul_pcount_eq_sum_sigma s

/-- `8 T(s) ≤ (s + 199) p(s)` for every `s`. -/
theorem eight_T_le (s : Nat) : 8 * Tcount s ≤ (s + 199) * pcount s := by
  rw [Tcount_eq, pcount_eq]
  exact OddPartHooksQuZangConjectureFails.CompDArith.eight_T_le s

/-- `5 T(s) < s p(s)` for every `s ≥ 332`. -/
theorem five_T_lt (s : Nat) (hs : 332 ≤ s) : 5 * Tcount s < s * pcount s := by
  rw [Tcount_eq, pcount_eq]
  exact OddPartHooksQuZangConjectureFails.CompDArith.five_T_lt s hs

/-- `C(2s + 1) ≤ p(s) + 2 T(s)`. -/
theorem Ccount_odd_le (s : Nat) : Ccount (2 * s + 1) ≤ pcount s + 2 * Tcount s := by
  rw [Ccount_eq, pcount_eq, Tcount_eq]
  exact OddPartHooksQuZangConjectureFails.CompDArith.Ccount_odd_le s

/-! ## Fixed-complement decomposition (`thm:compB`) -/

/-- Closed form of the corner term for even `H`: `Plin(H, c) = p(s) H/2 − T(s) − F(s)`, `s = ⌊c/2⌋`. -/
theorem Plin_even (H c : Nat) (hH : H % 2 = 0) :
    Plin H c = (pcount (c / 2) : Int) * ((H / 2 : Nat) : Int) - (Tcount (c / 2) : Int)
      - (Fcount (c / 2) : Int) := by
  rw [Plin_eq, pcount_eq, Tcount_eq, Fcount_eq]
  exact OddPartHooksQuZangConjectureFails.CompB.Plin_even H c hH

/-- Closed form of the corner term for odd `H`: `Plin(H, c) = p(s) (H+1)/2 − 2T(s) + F(s)`. -/
theorem Plin_odd (H c : Nat) (hH : H % 2 = 1) :
    Plin H c = (pcount (c / 2) : Int) * (((H + 1) / 2 : Nat) : Int) - 2 * (Tcount (c / 2) : Int)
      + (Fcount (c / 2) : Int) := by
  rw [Plin_eq, pcount_eq, Tcount_eq, Fcount_eq]
  exact OddPartHooksQuZangConjectureFails.CompB.Plin_odd H c hH

/-- The first-column generating-function count equals the number of partitions of `c` in which
exactly one size of odd part occurs (OEIS A090868). -/
theorem Ccol_eq_Ccount (c : Nat) : Ccol c = Ccount c := by
  rw [Ccol_eq, Ccount_eq]
  exact OddPartHooksQuZangConjectureFails.CompB.Ccol_eq_Ccount c

/-- **Fixed-complement decomposition.** For `c ≤ H` and `1 ≤ H`,
`b(H, H + c) = [c even] Plin(H, c) + R_{H mod 2}(c) + C(c)`. -/
theorem compB (c H : Nat) (hc : c ≤ H) (h1 : 1 ≤ H) :
    (b H (H + c) : Int) =
      (if c % 2 = 0 then Plin H c else 0) + (Rrow (H % 2) c : Int) + (Ccount c : Int) := by
  rw [b_eq, Plin_eq, Rrow_eq, Ccount_eq]
  exact OddPartHooksQuZangConjectureFails.CompB.compB c H (by omega)

/-- **Sharpness at `H = c − 1`.** The count exceeds the formula by `1` for even `c` and falls
short of it by `1` for odd `c`. -/
theorem compB_sharp (c : Nat) (hc : 2 ≤ c) :
    (b (c - 1) (2 * c - 1) : Int) =
      (if c % 2 = 0 then Plin (c - 1) c else 0) + (Rrow ((c - 1) % 2) c : Int) + (Ccount c : Int)
        + (if c % 2 = 0 then 1 else -1) := by
  rw [b_eq, Plin_eq, Rrow_eq, Ccount_eq]
  exact OddPartHooksQuZangConjectureFails.CompB.compB_sharp c hc

/-- For odd `c`, `b(H, H + c)` depends on `H ≥ c` only through `H mod 2`. -/
theorem compB_odd_parity (c H : Nat) (hc : c % 2 = 1) (hH : c ≤ H) :
    b (H + 2) (H + 2 + c) = b H (H + c) := by
  rw [b_eq, b_eq]
  exact OddPartHooksQuZangConjectureFails.CompB.compB_odd_parity c H hc hH

/-- For even `c`, `c ≤ H` and `1 ≤ H`, `b(H, H + c)` grows by `p(c/2)` per step `H ↦ H + 2`. -/
theorem compB_even_affine (c H : Nat) (hc : c % 2 = 0) (hH : c ≤ H) (h1 : 1 ≤ H) :
    (b (H + 2) (H + 2 + c) : Int) = (b H (H + c) : Int) + (pcount (c / 2) : Int) := by
  rw [b_eq, b_eq, pcount_eq]
  exact OddPartHooksQuZangConjectureFails.CompB.compB_even_affine c H hc (by omega)


/-! ## Near-band parity law (`thm:compD`): the universal part and the lifting -/

private lemma CompDEndpointAt_eq (c : Nat) :
    CompDEndpointAt c = OddPartHooksQuZangConjectureFails.CompD.EndpointAt c := by
  unfold CompDEndpointAt OddPartHooksQuZangConjectureFails.CompD.EndpointAt
  have hb : b = OddPartHooksQuZangConjectureFails.b := by
    funext k n; exact b_eq k n
  rw [hb]

/-- `U(c + 1) ≥ 0`: the first-row counts satisfy `R_1(c) ≤ R_0(c + 1)`. -/
theorem Rrow_one_le_zero (c : Nat) : Rrow 1 c ≤ Rrow 0 (c + 1) := by
  rw [Rrow_eq]
  exact OddPartHooksQuZangConjectureFails.CompD.Rrow_one_le_zero c

/-- `U(2s + 1) ≤ p(s) + T(s)`, where `U(c) = R_0(c) − R_1(c − 1)`. -/
theorem Rrow_odd_excess_le (s : Nat) :
    Rrow 0 (2 * s + 1) ≤ Rrow 1 (2 * s) + pcount s + Tcount s := by
  rw [Rrow_eq, pcount_eq, Tcount_eq]
  exact OddPartHooksQuZangConjectureFails.CompD.Rrow_odd_excess_le s

/-- Odd endpoint for `c = 2s + 1 ≥ 665`: `D(2s + 2, 4s + 3) < 0`. -/
theorem compD_odd_endpoint (s : Nat) (hs : 332 ≤ s) :
    b (2 * s + 2) (4 * s + 3) < b (2 * s + 3) (4 * s + 3) := by
  rw [b_eq, b_eq]
  exact OddPartHooksQuZangConjectureFails.CompD.compD_odd_endpoint s hs

/-- Even endpoint for `c = 2s ≥ 664`: `D(2s, 4s) ≥ 0`. -/
theorem compD_even_endpoint (s : Nat) (hs : 332 ≤ s) :
    b (2 * s + 1) (4 * s) ≤ b (2 * s) (4 * s) := by
  rw [b_eq, b_eq]
  exact OddPartHooksQuZangConjectureFails.CompD.compD_even_endpoint s hs

/-- Slope in `k` for odd `c ≤ k`: `D(k + 2, k + 2 + c) = D(k, k + c) − p((c − 1)/2)`. -/
theorem compD_odd_step (c k : Nat) (hc : c % 2 = 1) (hck : c ≤ k) :
    (b (k + 2) (k + 2 + c) : Int) - (b (k + 3) (k + 2 + c) : Int) =
      (b k (k + c) : Int) - (b (k + 1) (k + c) : Int) - (pcount (c / 2) : Int) := by
  rw [b_eq, b_eq, b_eq, b_eq, pcount_eq]
  exact OddPartHooksQuZangConjectureFails.CompD.compD_odd_step c k hc hck

/-- Slope in `k` for even `2 ≤ c ≤ k`: `D(k + 2, k + 2 + c) = D(k, k + c) + p(c/2)`. -/
theorem compD_even_step (c k : Nat) (hc : c % 2 = 0) (hc2 : 2 ≤ c) (hck : c ≤ k) :
    (b (k + 2) (k + 2 + c) : Int) - (b (k + 3) (k + 2 + c) : Int) =
      (b k (k + c) : Int) - (b (k + 1) (k + c) : Int) + (pcount (c / 2) : Int) := by
  rw [b_eq, b_eq, b_eq, b_eq, pcount_eq]
  exact OddPartHooksQuZangConjectureFails.CompD.compD_even_step c k hc hc2 hck

/-- **Near-band parity law from the endpoint sign at `c`.** For every even `k ≥ 20` and
`1 ≤ c ≤ k`, the endpoint sign `CompDEndpointAt c` gives: `D(k, k + c) < 0` if and only if `c`
is odd. -/
theorem compD_of_endpoints (k c : Nat) (he : k % 2 = 0) (hk : 20 ≤ k) (hc : 1 ≤ c)
    (hck : c ≤ k) (hc_end : CompDEndpointAt c) :
    b k (k + c) < b (k + 1) (k + c) ↔ c % 2 = 1 := by
  rw [CompDEndpointAt_eq] at hc_end
  rw [b_eq, b_eq]
  exact OddPartHooksQuZangConjectureFails.CompD.compD_of_endpointAt k c he hk hc hck hc_end

/-- Even complements from the endpoint sign at `c`: `D(k, k + c) ≥ 0` for every even `k` and
even `2 ≤ c ≤ k` with `CompDEndpointAt c`. -/
theorem compD_even_of_endpoints (k c : Nat) (he : k % 2 = 0) (hc : c % 2 = 0) (hc2 : 2 ≤ c)
    (hck : c ≤ k) (hc_end : CompDEndpointAt c) :
    b (k + 1) (k + c) ≤ b k (k + c) := by
  rw [CompDEndpointAt_eq] at hc_end
  rw [b_eq, b_eq]
  exact OddPartHooksQuZangConjectureFails.CompD.compD_even_of_endpointAt k c he hc hc2 hck hc_end

/-- The unrestricted endpoint: `D(k, 2k − 1) < 0` for even `k = 2m + 2 ≥ 20` with the endpoint
sign `CompDEndpointAt (2m + 1)` (no condition for `m ≥ 332`). -/
theorem compD_diag_of_endpoints (m : Nat) (hm : 9 ≤ m) (hc_end : CompDEndpointAt (2 * m + 1)) :
    b (2 * m + 2) (4 * m + 3) < b (2 * m + 3) (4 * m + 3) := by
  rw [CompDEndpointAt_eq] at hc_end
  rw [b_eq, b_eq]
  exact OddPartHooksQuZangConjectureFails.CompD.compD_diag_of_endpointAt m hm hc_end

end OddPartHooksQuZangConjectureFails.Spec

namespace OddPartHooksQuZangConjectureFails.SpecAux

/-- `b(H, n) = 0` for `n < H` over the frozen definitions (no hook of a partition of `n` exceeds
`n`). A helper for the kernel witnesses in `Sanity.lean`; not a compared statement. -/
theorem b_eq_zero_of_lt {H n : Nat} (h : n < H) : Spec.b H n = 0 := by
  rw [Spec.b_eq]
  exact OddPartHooksQuZangConjectureFails.Core.b_eq_zero_of_lt h

end OddPartHooksQuZangConjectureFails.SpecAux
