/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.CompDRow
public import OddPartHooksQuZangConjectureFails.CompB
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The near-band parity law (Theorem `thm:compD`): universal part and lifting

With `D(k, n) = b(k, n) − b(k + 1, n)`:

- the endpoints `D(2s + 2, 4s + 3) < 0` and `D(2s, 4s) ≥ 0` for every `s ≥ 332`
  (`compD_odd_endpoint`, `compD_even_endpoint`), from the fixed-complement decomposition
  (`CompB.compB`), the first-row bounds of `CompDRow`, `C(2s + 1) ≤ p(s) + 2T(s)` and the
  cutoffs `5T(s) < s p(s)`, `8T(s) ≤ (s + 199) p(s)`;
- the slopes `D(k + 2, k + 2 + c) = D(k, k + c) ∓ p(⌊c/2⌋)` for odd `c ≤ k` / even `2 ≤ c ≤ k`
  (`compD_odd_step`, `compD_even_step`);
- the lifting of the endpoint sign `EndpointAt c` at one complement `c` (a condition only for
  `1 ≤ c ≤ 663`, discharged unconditionally inside the Lean 4 kernel by `CompDEndpoints.lean`):
  to the parity law for even `k ≥ 20` with `1 ≤ c ≤ k` (`compD_of_endpointAt`), to
  `D(k, k + c) ≥ 0` for even `k` and even `2 ≤ c ≤ k` (`compD_even_of_endpointAt`), and to
  `D(k, 2k − 1) < 0` for even `k ≥ 20` with `c = k − 1` (`compD_diag_of_endpointAt`); and the
  global statements from the full input `Endpoints` as corollaries.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.CompD

open OddPartHooksQuZangConjectureFails

/-- The endpoint sign at a single complement `c`, stated over the library definitions;
`Spec.CompDEndpointAt` is the same proposition over the frozen definitions. -/
def EndpointAt (c : Nat) : Prop :=
  if c ≤ 19 then
    if c % 2 = 1 then b 20 (20 + c) < b 21 (20 + c)
    else if 2 ≤ c then b (c + 1) (c + c) ≤ b c (c + c)
    else True
  else if c ≤ 663 then
    if c % 2 = 1 then b (c + 1) (c + 1 + c) < b (c + 2) (c + 1 + c)
    else b (c + 1) (c + c) ≤ b c (c + c)
  else True

/-- The full finite endpoint input of Theorem `thm:compD` (`1 ≤ c ≤ 663`), over the library
definitions. It gives `EndpointAt c` for every `c` (`endpointAt_of_endpoints`). -/
def Endpoints : Prop :=
  (∀ c : Nat, c % 2 = 1 → c ≤ 19 → b 20 (20 + c) < b 21 (20 + c)) ∧
    (∀ c : Nat, c % 2 = 1 → 19 ≤ c → c ≤ 663 → b (c + 1) (c + 1 + c) < b (c + 2) (c + 1 + c)) ∧
    ∀ c : Nat, c % 2 = 0 → 2 ≤ c → c ≤ 662 → b (c + 1) (c + c) ≤ b c (c + c)

/-! ## Auxiliary bounds -/

/-- `T` is nondecreasing. -/
theorem Tcount_mono {s t : Nat} (h : s ≤ t) : Tcount s ≤ Tcount t := by
  rw [CompDArith.Tcount_eq_sum_tau, CompDArith.Tcount_eq_sum_tau, CompDArith.sum_range'_eq,
    CompDArith.sum_range'_eq]
  calc ∑ j ∈ Finset.Icc 1 s, CompDArith.tauL j * pcount (s - j)
      ≤ ∑ j ∈ Finset.Icc 1 s, CompDArith.tauL j * pcount (t - j) :=
        Finset.sum_le_sum (fun j _ =>
          Nat.mul_le_mul_left _ (CompDArith.pcount_mono (by omega)))
    _ ≤ ∑ j ∈ Finset.Icc 1 t, CompDArith.tauL j * pcount (t - j) :=
        Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right h)

theorem sum_half_length_le (l : List (List Nat)) :
    (l.map (fun ν => ν.length / 2)).sum ≤ (l.map List.length).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

/-- `F(s) ≤ T(s)`. -/
theorem Fcount_le_Tcount (s : Nat) : Fcount s ≤ Tcount s := sum_half_length_le _

/-! ## The endpoints for `c ≥ 664` -/

/-- Odd endpoint for `c = 2s + 1 ≥ 665`: `D(2s + 2, 4s + 3) < 0`. -/
theorem compD_odd_endpoint (s : Nat) (hs : 332 ≤ s) :
    b (2 * s + 2) (4 * s + 3) < b (2 * s + 3) (4 * s + 3) := by
  have h1 := CompB.compB (2 * s + 1) (2 * s + 2) (by omega)
  have h2 := CompB.compB (2 * s) (2 * s + 3) (by omega)
  rw [show 2 * s + 2 + (2 * s + 1) = 4 * s + 3 by omega, show (2 * s + 2) % 2 = 0 by omega,
    ite_eq_right (show ¬ (2 * s + 1) % 2 = 0 by omega)] at h1
  rw [show 2 * s + 3 + 2 * s = 4 * s + 3 by omega, show (2 * s + 3) % 2 = 1 by omega,
    ite_eq_left (show (2 * s) % 2 = 0 by omega), CompB.Plin_odd _ _ (by omega),
    show 2 * s / 2 = s by omega, show (2 * s + 3 + 1) / 2 = s + 2 by omega] at h2
  have hR := Rrow_odd_excess_le s
  have hC := CompDArith.Ccount_odd_le s
  have h5 := CompDArith.five_T_lt s hs
  have hR' : (Rrow 0 (2 * s + 1) : Int) ≤ Rrow 1 (2 * s) + pcount s + Tcount s := by
    exact_mod_cast hR
  have hC' : (Ccount (2 * s + 1) : Int) ≤ pcount s + 2 * Tcount s := by exact_mod_cast hC
  have h5' : (5 * Tcount s : Int) < (s : Int) * pcount s := by exact_mod_cast h5
  have hF : (0 : Int) ≤ Fcount s := Int.natCast_nonneg _
  have hC0 : (0 : Int) ≤ Ccount (2 * s) := Int.natCast_nonneg _
  have : (b (2 * s + 2) (4 * s + 3) : Int) < b (2 * s + 3) (4 * s + 3) := by
    rw [h1, h2]
    push_cast
    linarith
  exact_mod_cast this

/-- Even endpoint for `c = 2s ≥ 664`: `D(2s, 4s) ≥ 0`. -/
theorem compD_even_endpoint (s : Nat) (hs : 332 ≤ s) :
    b (2 * s + 1) (4 * s) ≤ b (2 * s) (4 * s) := by
  have h1 := CompB.compB (2 * s) (2 * s) (by omega)
  have h2 := CompB.compB (2 * s - 1) (2 * s + 1) (by omega)
  rw [show 2 * s + 2 * s = 4 * s by omega, ite_eq_left (show (2 * s) % 2 = 0 by omega),
    show (2 * s) % 2 = 0 by omega, CompB.Plin_even _ _ (by omega),
    show 2 * s / 2 = s by omega] at h1
  rw [show 2 * s + 1 + (2 * s - 1) = 4 * s by omega, show (2 * s + 1) % 2 = 1 by omega,
    ite_eq_right (show ¬ (2 * s - 1) % 2 = 0 by omega)] at h2
  have hR := Rrow_one_le_zero (2 * s - 1)
  rw [show 2 * s - 1 + 1 = 2 * s by omega] at hR
  have hC := CompDArith.Ccount_odd_le (s - 1)
  rw [show 2 * (s - 1) + 1 = 2 * s - 1 by omega] at hC
  have hp := CompDArith.pcount_mono (show s - 1 ≤ s by omega)
  have hT := Tcount_mono (show s - 1 ≤ s by omega)
  have hF := Fcount_le_Tcount s
  have h8 := CompDArith.eight_T_le s
  have hps := Nat.mul_le_mul_right (pcount s) hs
  have hR' : (Rrow 1 (2 * s - 1) : Int) ≤ Rrow 0 (2 * s) := by exact_mod_cast hR
  have hC' : (Ccount (2 * s - 1) : Int) ≤ pcount (s - 1) + 2 * Tcount (s - 1) := by
    exact_mod_cast hC
  have hp' : (pcount (s - 1) : Int) ≤ pcount s := by exact_mod_cast hp
  have hT' : (Tcount (s - 1) : Int) ≤ Tcount s := by exact_mod_cast hT
  have hF' : (Fcount s : Int) ≤ Tcount s := by exact_mod_cast hF
  have h8' : (8 * Tcount s : Int) ≤ ((s : Int) + 199) * pcount s := by exact_mod_cast h8
  have hps' : (332 * pcount s : Int) ≤ (s : Int) * pcount s := by exact_mod_cast hps
  have hC0 : (0 : Int) ≤ Ccount (2 * s) := Int.natCast_nonneg _
  have : (b (2 * s + 1) (4 * s) : Int) ≤ b (2 * s) (4 * s) := by
    rw [h1, h2]
    nlinarith
  exact_mod_cast this

/-! ## The slopes in `k` -/

/-- Slope in `k` for odd `c ≤ k`: `D(k + 2, k + 2 + c) = D(k, k + c) − p((c − 1)/2)`. -/
theorem compD_odd_step (c k : Nat) (hc : c % 2 = 1) (hck : c ≤ k) :
    (b (k + 2) (k + 2 + c) : Int) - (b (k + 3) (k + 2 + c) : Int) =
      (b k (k + c) : Int) - (b (k + 1) (k + c) : Int) - (pcount (c / 2) : Int) := by
  have h1 := CompB.compB_odd_parity c k hc hck
  have h2 := CompB.compB_even_affine (c - 1) (k + 1) (by omega) (by omega)
  rw [show k + 1 + 2 + (c - 1) = k + 2 + c by omega, show k + 1 + 2 = k + 3 by omega,
    show k + 1 + (c - 1) = k + c by omega, show (c - 1) / 2 = c / 2 by omega] at h2
  rw [h1, h2]
  ring

/-- Slope in `k` for even `2 ≤ c ≤ k`: `D(k + 2, k + 2 + c) = D(k, k + c) + p(c/2)`. -/
theorem compD_even_step (c k : Nat) (hc : c % 2 = 0) (hc2 : 2 ≤ c) (hck : c ≤ k) :
    (b (k + 2) (k + 2 + c) : Int) - (b (k + 3) (k + 2 + c) : Int) =
      (b k (k + c) : Int) - (b (k + 1) (k + c) : Int) + (pcount (c / 2) : Int) := by
  have h1 := CompB.compB_even_affine c k hc (by omega)
  have h2 := CompB.compB_odd_parity (c - 1) (k + 1) (by omega) (by omega)
  rw [show k + 1 + 2 + (c - 1) = k + 2 + c by omega, show k + 1 + 2 = k + 3 by omega,
    show k + 1 + (c - 1) = k + c by omega] at h2
  rw [h1, h2]
  ring

/-! ## Lifting the finite endpoints -/

/-- For odd `c ≤ k₀`, the defect `D(k₀ + 2t, k₀ + 2t + c)` is nonincreasing in `t`. -/
theorem odd_iter (c k₀ : Nat) (hc : c % 2 = 1) (hck : c ≤ k₀) : ∀ t : Nat,
    (b (k₀ + 2 * t) (k₀ + 2 * t + c) : Int) - (b (k₀ + 2 * t + 1) (k₀ + 2 * t + c) : Int) ≤
      (b k₀ (k₀ + c) : Int) - (b (k₀ + 1) (k₀ + c) : Int)
  | 0 => by simp
  | t + 1 => by
    have h := compD_odd_step c (k₀ + 2 * t) hc (by omega)
    have ih := odd_iter c k₀ hc hck t
    rw [show k₀ + 2 * (t + 1) = k₀ + 2 * t + 2 by omega,
      show k₀ + 2 * t + 2 + 1 = k₀ + 2 * t + 3 by omega, h]
    have : (0 : Int) ≤ pcount (c / 2) := Int.natCast_nonneg _
    linarith

/-- For even `2 ≤ c ≤ k₀`, the defect `D(k₀ + 2t, k₀ + 2t + c)` is nondecreasing in `t`. -/
theorem even_iter (c k₀ : Nat) (hc : c % 2 = 0) (hc2 : 2 ≤ c) (hck : c ≤ k₀) : ∀ t : Nat,
    (b k₀ (k₀ + c) : Int) - (b (k₀ + 1) (k₀ + c) : Int) ≤
      (b (k₀ + 2 * t) (k₀ + 2 * t + c) : Int) - (b (k₀ + 2 * t + 1) (k₀ + 2 * t + c) : Int)
  | 0 => by simp
  | t + 1 => by
    have h := compD_even_step c (k₀ + 2 * t) hc hc2 (by omega)
    have ih := even_iter c k₀ hc hc2 hck t
    rw [show k₀ + 2 * (t + 1) = k₀ + 2 * t + 2 by omega,
      show k₀ + 2 * t + 2 + 1 = k₀ + 2 * t + 3 by omega, h]
    have : (0 : Int) ≤ pcount (c / 2) := Int.natCast_nonneg _
    linarith

theorem odd_lift (c k₀ k : Nat) (hc : c % 2 = 1) (hck : c ≤ k₀) (hk : k₀ ≤ k)
    (hpar : k % 2 = k₀ % 2) (hbase : b k₀ (k₀ + c) < b (k₀ + 1) (k₀ + c)) :
    b k (k + c) < b (k + 1) (k + c) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = k₀ + 2 * t := ⟨(k - k₀) / 2, by omega⟩
  have h := odd_iter c k₀ hc hck t
  have hb : (b k₀ (k₀ + c) : Int) < b (k₀ + 1) (k₀ + c) := by exact_mod_cast hbase
  have : (b (k₀ + 2 * t) (k₀ + 2 * t + c) : Int) < b (k₀ + 2 * t + 1) (k₀ + 2 * t + c) := by
    linarith
  exact_mod_cast this

theorem even_lift (c k₀ k : Nat) (hc : c % 2 = 0) (hc2 : 2 ≤ c) (hck : c ≤ k₀) (hk : k₀ ≤ k)
    (hpar : k % 2 = k₀ % 2) (hbase : b (k₀ + 1) (k₀ + c) ≤ b k₀ (k₀ + c)) :
    b (k + 1) (k + c) ≤ b k (k + c) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = k₀ + 2 * t := ⟨(k - k₀) / 2, by omega⟩
  have h := even_iter c k₀ hc hc2 hck t
  have hb : (b (k₀ + 1) (k₀ + c) : Int) ≤ b k₀ (k₀ + c) := by exact_mod_cast hbase
  have : (b (k₀ + 2 * t + 1) (k₀ + 2 * t + c) : Int) ≤ b (k₀ + 2 * t) (k₀ + 2 * t + c) := by
    linarith
  exact_mod_cast this

/-! ### The endpoint sign at one complement -/

theorem endpointAt_odd_small {c : Nat} (hc : c % 2 = 1) (h19 : c ≤ 19) (h : EndpointAt c) :
    b 20 (20 + c) < b 21 (20 + c) := by
  unfold EndpointAt at h
  simpa only [h19, hc, ↓reduceIte] using h

theorem endpointAt_odd_mid {c : Nat} (hc : c % 2 = 1) (h19 : ¬ c ≤ 19) (h663 : c ≤ 663)
    (h : EndpointAt c) : b (c + 1) (c + 1 + c) < b (c + 2) (c + 1 + c) := by
  unfold EndpointAt at h
  simpa only [h19, h663, hc, ↓reduceIte] using h

theorem endpointAt_even {c : Nat} (hc : c % 2 = 0) (hc2 : 2 ≤ c) (h662 : c ≤ 662)
    (h : EndpointAt c) : b (c + 1) (c + c) ≤ b c (c + c) := by
  unfold EndpointAt at h
  have hodd : ¬ c % 2 = 1 := by omega
  have h663 : c ≤ 663 := by omega
  by_cases h19 : c ≤ 19
  · simpa only [h19, hodd, hc2, ↓reduceIte] using h
  · simpa only [h19, h663, hodd, ↓reduceIte] using h

/-- The full finite input gives the endpoint sign at every complement. -/
theorem endpointAt_of_endpoints (hE : Endpoints) (c : Nat) : EndpointAt c := by
  unfold EndpointAt
  by_cases h19 : c ≤ 19
  · by_cases hc : c % 2 = 1
    · simpa only [h19, hc, ↓reduceIte] using hE.1 c hc h19
    · by_cases hc2 : 2 ≤ c
      · simpa only [h19, hc, hc2, ↓reduceIte] using hE.2.2 c (by omega) hc2 (by omega)
      · simp only [h19, hc, hc2, ↓reduceIte]
  · by_cases h663 : c ≤ 663
    · by_cases hc : c % 2 = 1
      · simpa only [h19, h663, hc, ↓reduceIte] using hE.2.1 c hc (by omega) h663
      · simpa only [h19, h663, hc, ↓reduceIte] using hE.2.2 c (by omega) (by omega) (by omega)
    · simp only [h19, h663, ↓reduceIte]

/-! ### Lifting the endpoint sign at one complement -/

/-- Even complements from the endpoint sign at `c`: `D(k, k + c) ≥ 0` for every even `k` and
even `2 ≤ c ≤ k`. -/
theorem compD_even_of_endpointAt (k c : Nat) (he : k % 2 = 0) (hc : c % 2 = 0) (hc2 : 2 ≤ c)
    (hck : c ≤ k) (hc_end : EndpointAt c) :
    b (k + 1) (k + c) ≤ b k (k + c) := by
  refine even_lift c c k hc hc2 (le_refl c) hck (by omega) ?_
  by_cases h : c ≤ 662
  · exact endpointAt_even hc hc2 h hc_end
  · obtain ⟨s, rfl⟩ : ∃ s, c = 2 * s := ⟨c / 2, by omega⟩
    have := compD_even_endpoint s (by omega)
    rwa [show 2 * s + 2 * s = 4 * s by omega]

/-- Odd `c ≤ k` with `k ≥ 20` even: `D(k, k + c) < 0` from the endpoint sign at `c`. -/
theorem compD_odd_of_endpointAt (k c : Nat) (he : k % 2 = 0) (hk : 20 ≤ k) (hc : c % 2 = 1)
    (hck : c ≤ k) (hc_end : EndpointAt c) :
    b k (k + c) < b (k + 1) (k + c) := by
  by_cases h19 : c ≤ 19
  · exact odd_lift c 20 k hc (by omega) hk (by omega) (endpointAt_odd_small hc h19 hc_end)
  · by_cases h663 : c ≤ 663
    · exact odd_lift c (c + 1) k hc (by omega) (by omega) (by omega)
        (endpointAt_odd_mid hc h19 h663 hc_end)
    · obtain ⟨s, rfl⟩ : ∃ s, c = 2 * s + 1 := ⟨c / 2, by omega⟩
      refine odd_lift (2 * s + 1) (2 * s + 2) k hc (by omega) (by omega) (by omega) ?_
      have := compD_odd_endpoint s (by omega)
      rwa [show 2 * s + 2 + (2 * s + 1) = 4 * s + 3 by omega]

/-- **Near-band parity law from the endpoint sign at `c`.** For every even `k ≥ 20` and
`1 ≤ c ≤ k`, `D(k, k + c) < 0` if and only if `c` is odd. -/
theorem compD_of_endpointAt (k c : Nat) (he : k % 2 = 0) (hk : 20 ≤ k) (hc : 1 ≤ c)
    (hck : c ≤ k) (hc_end : EndpointAt c) :
    b k (k + c) < b (k + 1) (k + c) ↔ c % 2 = 1 := by
  constructor
  · intro h
    by_contra ho
    have := compD_even_of_endpointAt k c he (by omega) (by omega) hck hc_end
    omega
  · intro ho
    exact compD_odd_of_endpointAt k c he hk ho hck hc_end

/-- The unrestricted endpoint: `D(k, 2k − 1) < 0` for even `k = 2m + 2 ≥ 20` from the endpoint
sign at `2m + 1` (no condition for `m ≥ 332`). -/
theorem compD_diag_of_endpointAt (m : Nat) (hm : 9 ≤ m) (hc_end : EndpointAt (2 * m + 1)) :
    b (2 * m + 2) (4 * m + 3) < b (2 * m + 3) (4 * m + 3) := by
  have := compD_odd_of_endpointAt (2 * m + 2) (2 * m + 1) (by omega) (by omega) (by omega)
    (by omega) hc_end
  rwa [show 2 * m + 2 + (2 * m + 1) = 4 * m + 3 by omega,
    show 2 * m + 2 + 1 = 2 * m + 3 by omega] at this

/-! ### The global statements from the full finite input -/

theorem compD_even_of_endpoints (hE : Endpoints) (k c : Nat) (he : k % 2 = 0)
    (hc : c % 2 = 0) (hc2 : 2 ≤ c) (hck : c ≤ k) :
    b (k + 1) (k + c) ≤ b k (k + c) :=
  compD_even_of_endpointAt k c he hc hc2 hck (endpointAt_of_endpoints hE c)

theorem compD_of_endpoints (hE : Endpoints) (k c : Nat) (he : k % 2 = 0) (hk : 20 ≤ k)
    (hc : 1 ≤ c) (hck : c ≤ k) :
    b k (k + c) < b (k + 1) (k + c) ↔ c % 2 = 1 :=
  compD_of_endpointAt k c he hk hc hck (endpointAt_of_endpoints hE c)

theorem compD_diag_of_endpoints (hE : Endpoints) (m : Nat) (hm : 9 ≤ m) :
    b (2 * m + 2) (4 * m + 3) < b (2 * m + 3) (4 * m + 3) :=
  compD_diag_of_endpointAt m hm (endpointAt_of_endpoints hE (2 * m + 1))

end OddPartHooksQuZangConjectureFails.CompD
