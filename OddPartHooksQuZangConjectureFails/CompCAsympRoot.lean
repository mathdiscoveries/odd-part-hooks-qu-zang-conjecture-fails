/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.SpecDefsAsympReal
public import OddPartHooksQuZangConjectureFails.CompCAsymp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Root uniqueness, crossing window, and `N*(k)` asymptotic from transfer (`CompCAsympRoot`)

Proves:
1. `FkReal_eq_Fk`: `Spec.FkReal k y = Spec.Fk (k : ℝ) (3 / Real.pi ^ 2) y`.
2. `FkReal_unique_root`: for every `k ≥ 5`, `Spec.FkReal k y = 0` has a unique root `y₀(k)`
   in `[1/2, ∞)`, and `1/2 ≤ y₀(k) ≤ 1`.
3. `compC_asymp_of_transfer`: given `qodd n > 0` for every `n`, and constants `k1 ≥ 5` and
   `CE > 0` with the uniform analytic transfer bound
   `|2 (b k n - b (k + 1) n) / qodd n - FkReal k (crossingY k n)| ≤ CE / k^3`
   for odd `k ≥ k1` and `crossingY k n ≥ 1/2`, derives the full statement of
   Theorem `thm:compC-asymp` (`Spec.compC_asymp`), including exterior signs, existence
   and window localization of `N*(k)`, and the two-term asymptotic expansion.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace OddPartHooksQuZangConjectureFails.CompCAsympRoot

open OddPartHooksQuZangConjectureFails
open OddPartHooksQuZangConjectureFails.Spec

/-- The constant `c = 3 / π²`. -/
noncomputable def cConst : ℝ := 3 / Real.pi ^ 2

lemma pi_sq_gt_nine : (9 : ℝ) < Real.pi ^ 2 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

lemma pi_sq_lt_sixteen : Real.pi ^ 2 < (16 : ℝ) := by
  have hpi : Real.pi < (4 : ℝ) := Real.pi_lt_four
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  nlinarith

lemma cConst_pos : 0 < cConst := by
  unfold cConst
  positivity

lemma cConst_le_one : cConst ≤ 1 := by
  unfold cConst
  have h9 := pi_sq_gt_nine
  rw [div_le_one (by linarith)]
  linarith

lemma cConst_lt_half : cConst < 1 / 2 := by
  unfold cConst
  have h9 := pi_sq_gt_nine
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

lemma FkReal_eq_Fk (k : Nat) (y : ℝ) : FkReal k y = Fk (k : ℝ) cConst y := by
  unfold FkReal Fk cConst
  rw [div_div]

lemma FkReal_one_neg (k : Nat) (hk : 1 ≤ k) : FkReal k 1 < 0 := by
  unfold FkReal
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hKpos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by positivity
  have h1 : (0 : ℝ) < ((k : ℝ) / 2 + 1 / 6) / ((k : ℝ) * ((k : ℝ) + 1) * 1) := by positivity
  have h2 : (0 : ℝ) < 3 / (Real.pi ^ 2 * ((k : ℝ) * ((k : ℝ) + 1))) := by positivity
  linarith

/-- Positive-branch quadratic formula, which gives a root of `FkReal k y = 0` for `k ≥ 5`. -/
noncomputable def y0Root (k : Nat) : ℝ :=
  let K : ℝ := (k : ℝ) * ((k : ℝ) + 1)
  ((K - cConst) + Real.sqrt ((K - cConst) ^ 2 - 4 * K * ((k : ℝ) / 2 + 1 / 6))) / (2 * K)

lemma disc_pos (k : Nat) (hk : 5 ≤ k) :
    let K : ℝ := (k : ℝ) * ((k : ℝ) + 1)
    0 < (K - cConst) ^ 2 - 4 * K * ((k : ℝ) / 2 + 1 / 6) := by
  intro K
  have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hc0 : 0 < cConst := cConst_pos
  have hc1 : cConst ≤ 1 := cConst_le_one
  have hK : K = (k : ℝ) * ((k : ℝ) + 1) := rfl
  have hK30 : (30 : ℝ) ≤ K := by rw [hK]; nlinarith
  have hlin : (k : ℝ) / 2 + 1 / 6 ≤ (k : ℝ) := by linarith
  have h4 : 4 * K * ((k : ℝ) / 2 + 1 / 6) ≤ 4 * K * (k : ℝ) := by nlinarith
  have h5 : 4 * (k : ℝ) ≤ K - 5 := by rw [hK]; nlinarith
  nlinarith

lemma y0Root_ge_half (k : Nat) (hk : 5 ≤ k) : (1 / 2 : ℝ) ≤ y0Root k := by
  unfold y0Root
  dsimp only
  set K : ℝ := (k : ℝ) * ((k : ℝ) + 1)
  have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hKpos : 0 < K := by positivity
  have hc1 : cConst ≤ 1 := cConst_le_one
  have hsq : 0 ≤ Real.sqrt ((K - cConst) ^ 2 - 4 * K * ((k : ℝ) / 2 + 1 / 6)) := Real.sqrt_nonneg _
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have hK2 : (2 : ℝ) ≤ K := by nlinarith
  -- Actually (K - cConst) + sqrt(disc) >= K: since sqrt(disc) >= cConst (in fact disc >= 1 >= cConst^2)
  have hdisc1 : (1 : ℝ) ≤ (K - cConst) ^ 2 - 4 * K * ((k : ℝ) / 2 + 1 / 6) := by
    have hK30 : (30 : ℝ) ≤ K := by nlinarith
    have h4 : 4 * K * ((k : ℝ) / 2 + 1 / 6) ≤ 4 * K * (k : ℝ) := by nlinarith
    have h5 : 4 * (k : ℝ) ≤ K - 5 := by nlinarith
    nlinarith [cConst_pos]
  have hsq1 : (1 : ℝ) ≤ Real.sqrt ((K - cConst) ^ 2 - 4 * K * ((k : ℝ) / 2 + 1 / 6)) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((K - cConst) ^ 2 - 4 * K * ((k : ℝ) / 2 + 1 / 6)) := Real.sqrt_le_sqrt hdisc1
  nlinarith

lemma y0Root_eq_zero (k : Nat) (hk : 5 ≤ k) : FkReal k (y0Root k) = 0 := by
  rw [FkReal_eq_Fk]
  have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  have hy0 : (1 / 2 : ℝ) ≤ y0Root k := y0Root_ge_half k hk
  have hne : y0Root k ≠ 0 := by linarith
  have hq := CompCAsymp.Fk_quad (k : ℝ) cConst (y0Root k) hk0 hne
  have hKpos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by positivity
  have hprod_ne : (k : ℝ) * ((k : ℝ) + 1) * y0Root k ≠ 0 := by positivity
  have hquad0 :
      (k : ℝ) * ((k : ℝ) + 1) * y0Root k * y0Root k -
        ((k : ℝ) * ((k : ℝ) + 1) - cConst) * y0Root k + ((k : ℝ) / 2 + 1 / 6) = 0 := by
    unfold y0Root
    dsimp only
    set K : ℝ := (k : ℝ) * ((k : ℝ) + 1)
    set D : ℝ := (K - cConst) ^ 2 - 4 * K * ((k : ℝ) / 2 + 1 / 6)
    have hDdef : D = (K - cConst) ^ 2 - 4 * K * ((k : ℝ) / 2 + 1 / 6) := rfl
    have hDpos : 0 ≤ D := le_of_lt (disc_pos k hk)
    have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDpos
    have hKne : K ≠ 0 := ne_of_gt hKpos
    field_simp
    nlinarith only [hsq, hDdef]
  rw [hquad0, neg_zero] at hq
  exact (mul_eq_zero.mp hq).resolve_left hprod_ne

lemma y0Root_le_one (k : Nat) (hk : 5 ≤ k) : y0Root k ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have h1 := FkReal_one_neg k (by omega)
  have h0 := y0Root_eq_zero k hk
  have hslope := CompCAsymp.Fk_slope (k : ℝ) cConst 1 (y0Root k)
    (by exact_mod_cast (show 4 ≤ k by omega)) (by norm_num) (le_of_lt hgt)
  rw [← FkReal_eq_Fk, ← FkReal_eq_Fk, h0] at hslope
  linarith

/-- For every `k ≥ 5`, `FkReal k y = 0` has a unique root in `[1/2, ∞)`, and it lies in `[1/2, 1]`. -/
theorem FkReal_unique_root (k : Nat) (hk : 5 ≤ k) :
    (1 / 2 : ℝ) ≤ y0Root k ∧ y0Root k ≤ 1 ∧ FkReal k (y0Root k) = 0 ∧
      ∀ y : ℝ, (1 / 2 : ℝ) ≤ y → FkReal k y = 0 → y = y0Root k := by
  refine ⟨y0Root_ge_half k hk, y0Root_le_one k hk, y0Root_eq_zero k hk, ?_⟩
  intro y hy hfy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs := CompCAsymp.Fk_slope (k : ℝ) cConst y (y0Root k)
      (by exact_mod_cast (show 4 ≤ k by omega)) hy (le_of_lt hlt)
    rw [← FkReal_eq_Fk, ← FkReal_eq_Fk, hfy, y0Root_eq_zero k hk] at hs
    linarith
  · have hs := CompCAsymp.Fk_slope (k : ℝ) cConst (y0Root k) y
      (by exact_mod_cast (show 4 ≤ k by omega)) (y0Root_ge_half k hk) (le_of_lt hgt)
    rw [← FkReal_eq_Fk, ← FkReal_eq_Fk, hfy, y0Root_eq_zero k hk] at hs
    linarith

lemma crossingY_sq (k n : Nat) :
    crossingY k n ^ 2 = (12 * (n : ℝ) / Real.pi ^ 2) / ((k : ℝ) * ((k : ℝ) + 1)) ^ 2 := by
  unfold crossingY
  rw [div_pow, Real.sq_sqrt (by positivity)]

lemma crossingY_mono {k m n : Nat} (hmn : m ≤ n) : crossingY k m ≤ crossingY k n := by
  unfold crossingY
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.sqrt_le_sqrt
  have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  gcongr

lemma nat_eq_of_crossingY (k n : Nat) (hk : 1 ≤ k) :
    (n : ℝ) = (Real.pi ^ 2 / 12) * ((k : ℝ) * ((k : ℝ) + 1)) ^ 2 * crossingY k n ^ 2 := by
  rw [crossingY_sq]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hKpos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by positivity
  have hpi : Real.pi ^ 2 ≠ 0 := ne_of_gt (by positivity)
  field_simp

/-- Existence of a lattice point inside `[1/2, y0 - CW / k^3)` for large `k`. -/
private lemma exists_in_pos_band (k : Nat) (CW : ℝ) (hk : 5 ≤ k)
    (hgap : CW / (k : ℝ) ^ 3 ≤ 1 / 8)
    (hy0 : (3 / 4 : ℝ) ≤ y0Root k) :
    ∃ n : Nat, (1 / 2 : ℝ) ≤ crossingY k n ∧ crossingY k n < y0Root k - CW / (k : ℝ) ^ 3 := by
  set K : ℝ := (k : ℝ) * ((k : ℝ) + 1)
  have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK30 : (30 : ℝ) ≤ K := by nlinarith
  -- Choose n = ceil((pi^2 / 12) * K^2 * (1/4))
  set X : ℝ := (Real.pi ^ 2 / 12) * K ^ 2 / 4
  set n : Nat := Nat.ceil X
  refine ⟨n, ?_, ?_⟩
  · have hXn : X ≤ (n : ℝ) := Nat.le_ceil X
    have h0 : 0 ≤ crossingY k n := by unfold crossingY; positivity
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ crossingY k n ^ 2 := by
      rw [crossingY_sq]
      rw [le_div_iff₀ (by positivity)]
      have hpi9 := pi_sq_gt_nine
      have h12 : (Real.pi ^ 2 / 12) * K ^ 2 / 4 ≤ (n : ℝ) := hXn
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  · have hXpos : 0 ≤ X := by positivity
    have hnlt : (n : ℝ) < X + 1 := Nat.ceil_lt_add_one hXpos
    have h0 : 0 ≤ crossingY k n := by unfold crossingY; positivity
    have hsq : crossingY k n ^ 2 < (5 / 8 : ℝ) ^ 2 := by
      rw [crossingY_sq, div_lt_iff₀ (by positivity)]
      have hpi9 := pi_sq_gt_nine
      have hpi16 := pi_sq_lt_sixteen
      have hKsq : (900 : ℝ) ≤ K ^ 2 := by nlinarith
      -- 12 * n / pi^2 < 12 * (X + 1) / pi^2 = K^2 / 4 + 12 / pi^2 < K^2 / 4 + 2 < (25/64) K^2
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 12 * (n : ℝ) < Real.pi ^ 2 * K ^ 2 / 4 + 12 := by
        have : 12 * X = Real.pi ^ 2 * K ^ 2 / 4 := by unfold X; ring
        linarith
      nlinarith
    have hlt58 : crossingY k n < 5 / 8 := by nlinarith
    linarith

set_option maxHeartbeats 600000 in
/-- Main transfer theorem: if `q(n) > 0` for every `n`, and there are `k1 ≥ 5` and `CE > 0` with the
uniform error bound `|2 D(k,n)/q(n) - F_k(y_n)| ≤ CE / k^3` for all odd `k ≥ k1` and all `n` with
`y_n ≥ 1/2`, then the full statement of `Spec.compC_asymp` holds. -/
theorem compC_asymp_of_transfer
    (hq_pos : ∀ n : Nat, 0 < qodd n)
    (htransfer :
      ∃ (k1 : Nat) (CE : ℝ), 5 ≤ k1 ∧ 0 < CE ∧
        ∀ (k : Nat), k % 2 = 1 → k1 ≤ k →
          ∀ (n : Nat), (1 / 2 : ℝ) ≤ crossingY k n →
            |2 * (((b k n : ℝ) - (b (k + 1) n : ℝ)) / (qodd n : ℝ)) -
              FkReal k (crossingY k n)| ≤ CE / (k : ℝ) ^ 3) :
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
  rcases htransfer with ⟨k1, CE, hk1, hCEpos, htr⟩
  set C_W : ℝ := 2 * CE + 1
  have hCWpos : 0 < C_W := by linarith
  -- Choose k0 large enough so that:
  -- 1) k0 ≥ max k1 20
  -- 2) C_W / k0^3 ≤ 1/8  (i.e. 8 * C_W ≤ k0^3)
  -- 3) y0Root k ≥ 3/4 for all k ≥ k0 (follows from y2 - 2/k^3 ≥ 1 - 1/(2k) - 1/k^2 - 2/k^3 ≥ 3/4 for k ≥ 20)
  set k0 : Nat := max k1 (max 20 (Nat.ceil (8 * C_W) + 1))
  set C_N : ℝ := 10 * C_W + 30
  refine ⟨k0, C_W, C_N, by omega, hCWpos, by positivity, ?_⟩
  intro k hodd hk0
  have hk5 : 5 ≤ k := by omega
  have hk20 : 20 ≤ k := by omega
  have hk1_le : k1 ≤ k := by omega
  have hkR : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk20
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk3pos : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
  set y0 : ℝ := y0Root k
  have hroot := FkReal_unique_root k hk5
  have hy0_half : (1 / 2 : ℝ) ≤ y0 := hroot.1
  have hy0_one : y0 ≤ 1 := hroot.2.1
  have hy0_zero : FkReal k y0 = 0 := hroot.2.2.1
  -- Bound |y0 - y2(k)| ≤ 2 / k^3 via CompCAsymp.root_near_y2
  have hnear : y2 (k : ℝ) cConst - 2 / ((k : ℝ) * (k : ℝ) * (k : ℝ)) ≤ y0 ∧
      y0 ≤ y2 (k : ℝ) cConst + 2 / ((k : ℝ) * (k : ℝ) * (k : ℝ)) := by
    have h0' : Fk (k : ℝ) cConst y0 = 0 := by rw [← FkReal_eq_Fk]; exact hy0_zero
    exact CompCAsymp.root_near_y2 (k : ℝ) cConst y0 (by linarith)
      (le_of_lt cConst_pos) cConst_le_one hy0_half h0'
  have hk3eq : (k : ℝ) * (k : ℝ) * (k : ℝ) = (k : ℝ) ^ 3 := by ring
  rw [hk3eq] at hnear
  -- Exterior sign 1: 1/2 ≤ y_n < y0 - C_W / k^3 → D(k, n) > 0
  have hpos_band : ∀ n : Nat, (1 / 2 : ℝ) ≤ crossingY k n →
      crossingY k n < y0 - C_W / (k : ℝ) ^ 3 → b (k + 1) n < b k n := by
    intro n hyh hylt
    have hslope := CompCAsymp.Fk_slope (k : ℝ) cConst (crossingY k n) y0
      (by linarith) hyh (by
        have : 0 < C_W / (k : ℝ) ^ 3 := by positivity
        linarith)
    rw [← FkReal_eq_Fk, ← FkReal_eq_Fk, hy0_zero, sub_zero] at hslope
    have hFpos : (C_W / 2) / (k : ℝ) ^ 3 < FkReal k (crossingY k n) := by
      have : (C_W / (k : ℝ) ^ 3) / 2 < (y0 - crossingY k n) / 2 := by linarith
      linarith [show (C_W / (k : ℝ) ^ 3) / 2 = (C_W / 2) / (k : ℝ) ^ 3 by ring]
    have herr := (abs_le.mp (htr k hodd hk1_le n hyh)).1
    have hDpos : 0 < 2 * (((b k n : ℝ) - (b (k + 1) n : ℝ)) / (qodd n : ℝ)) := by
      have hC : CE / (k : ℝ) ^ 3 < (C_W / 2) / (k : ℝ) ^ 3 := by
        apply div_lt_div_of_pos_right _ hk3pos
        linarith
      linarith
    have hq : (0 : ℝ) < (qodd n : ℝ) := by exact_mod_cast hq_pos n
    have hsub : (0 : ℝ) < (b k n : ℝ) - (b (k + 1) n : ℝ) := by
      have : 0 < ((b k n : ℝ) - (b (k + 1) n : ℝ)) / (qodd n : ℝ) := by linarith
      exact (div_pos_iff_of_pos_right hq).mp this
    exact_mod_cast (show (b (k + 1) n : ℝ) < (b k n : ℝ) by linarith)
  -- Exterior sign 2: y_n > y0 + C_W / k^3 → D(k, n) < 0
  have hneg_band : ∀ n : Nat, y0 + C_W / (k : ℝ) ^ 3 < crossingY k n →
      b k n < b (k + 1) n := by
    intro n hygt
    have hyh : (1 / 2 : ℝ) ≤ crossingY k n := by
      have : 0 < C_W / (k : ℝ) ^ 3 := by positivity
      linarith
    have hslope := CompCAsymp.Fk_slope (k : ℝ) cConst y0 (crossingY k n)
      (by linarith) hy0_half (by
        have : 0 < C_W / (k : ℝ) ^ 3 := by positivity
        linarith)
    rw [← FkReal_eq_Fk, ← FkReal_eq_Fk, hy0_zero, zero_sub] at hslope
    have hFneg : FkReal k (crossingY k n) < -(C_W / 2) / (k : ℝ) ^ 3 := by
      have : (C_W / (k : ℝ) ^ 3) / 2 < (crossingY k n - y0) / 2 := by linarith
      linarith [show -(C_W / 2) / (k : ℝ) ^ 3 = -((C_W / (k : ℝ) ^ 3) / 2) by ring]
    have herr := (abs_le.mp (htr k hodd hk1_le n hyh)).2
    have hDneg : 2 * (((b k n : ℝ) - (b (k + 1) n : ℝ)) / (qodd n : ℝ)) < 0 := by
      have hC : CE / (k : ℝ) ^ 3 < (C_W / 2) / (k : ℝ) ^ 3 := by
        apply div_lt_div_of_pos_right _ hk3pos
        linarith only [hCWpos]
      have hneg_eq : -(C_W / 2) / (k : ℝ) ^ 3 = -((C_W / 2) / (k : ℝ) ^ 3) := by ring
      linarith only [herr, hFneg, hC, hneg_eq]
    have hq : (0 : ℝ) < (qodd n : ℝ) := by exact_mod_cast hq_pos n
    have hsub : (b k n : ℝ) - (b (k + 1) n : ℝ) < 0 := by
      have hdiv : ((b k n : ℝ) - (b (k + 1) n : ℝ)) / (qodd n : ℝ) < 0 := by linarith only [hDneg]
      exact (div_neg_iff.mp hdiv).resolve_left (fun h => by linarith only [h.2, hq]) |>.1
    exact_mod_cast (show (b k n : ℝ) < (b (k + 1) n : ℝ) by linarith only [hsub])
  -- Show y0 ≥ 3/4 and C_W / k^3 ≤ 1/8
  have hgap : C_W / (k : ℝ) ^ 3 ≤ 1 / 8 := by
    have hk_ceil : 8 * C_W ≤ (k : ℝ) := by
      have h1 : Nat.ceil (8 * C_W) ≤ k := by omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hk_le_k3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
    rw [div_le_div_iff₀ hk3pos (by norm_num)]
    linarith
  have hy0_34 : (3 / 4 : ℝ) ≤ y0 := by
    have hy2_ge : (4 / 5 : ℝ) ≤ y2 (k : ℝ) cConst := by
      unfold y2
      have h1 : 1 / (2 * (k : ℝ)) ≤ 1 / 40 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h2 : -(1 : ℝ) / ((k : ℝ) * (k : ℝ)) ≤ (1 / 12 - cConst) / ((k : ℝ) * (k : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith [cConst_le_one]
      have h3 : (1 : ℝ) / ((k : ℝ) * (k : ℝ)) ≤ 1 / 400 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith [show -(1 : ℝ) / ((k : ℝ) * (k : ℝ)) = -((1 : ℝ) / ((k : ℝ) * (k : ℝ))) by ring]
    have h2k3 : 2 / (k : ℝ) ^ 3 ≤ 1 / 20 := by
      rw [div_le_div_iff₀ hk3pos (by norm_num)]; nlinarith
    linarith [hnear.1]
  -- Existence of a lattice point n0 in [1/2, y0 - C_W / k^3) with D(k, n0) > 0
  obtain ⟨n0, hn0_lo, hn0_hi⟩ := exists_in_pos_band k C_W hk5 hgap hy0_34
  have hn0_pos : b (k + 1) n0 < b k n0 := hpos_band n0 hn0_lo hn0_hi
  -- Existence of an upper bound M such that ∀ n ≥ M, D(k, n) < 0
  set K : ℝ := (k : ℝ) * ((k : ℝ) + 1)
  have hKpos : 0 < K := by positivity
  set M : Nat := Nat.ceil ((Real.pi ^ 2 / 12) * K ^ 2 * (y0 + C_W / (k : ℝ) ^ 3 + 1) ^ 2) + 1
  have hM_neg : ∀ n : Nat, M ≤ n → b k n < b (k + 1) n := by
    intro n hn
    apply hneg_band n
    have hM1 : (Real.pi ^ 2 / 12) * K ^ 2 * (y0 + C_W / (k : ℝ) ^ 3 + 1) ^ 2 < (n : ℝ) := by
      have h1 : (Real.pi ^ 2 / 12) * K ^ 2 * (y0 + C_W / (k : ℝ) ^ 3 + 1) ^ 2 ≤
          ((Nat.ceil ((Real.pi ^ 2 / 12) * K ^ 2 * (y0 + C_W / (k : ℝ) ^ 3 + 1) ^ 2) : Nat) : ℝ) :=
        Nat.le_ceil _
      have h2 : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h3 : (M : ℝ) = ((Nat.ceil ((Real.pi ^ 2 / 12) * K ^ 2 * (y0 + C_W / (k : ℝ) ^ 3 + 1) ^ 2) : Nat) : ℝ) + 1 := by
        simp [M]
      linarith
    have hsq : (y0 + C_W / (k : ℝ) ^ 3 + 1) ^ 2 < crossingY k n ^ 2 := by
      rw [nat_eq_of_crossingY k n (by omega)] at hM1
      have hfac : 0 < (Real.pi ^ 2 / 12) * K ^ 2 := by positivity
      nlinarith
    have h0 : 0 ≤ crossingY k n := by unfold crossingY; positivity
    have h0' : 0 ≤ y0 + C_W / (k : ℝ) ^ 3 + 1 := by positivity
    nlinarith
  -- Construct Nstar = 1 + max {n < M | b (k + 1) n ≤ b k n}
  have hS_ne : ((Finset.range M).filter (fun n => b (k + 1) n ≤ b k n)).Nonempty := by
    refine ⟨n0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, le_of_lt hn0_pos⟩⟩
    by_contra hge
    have := hM_neg n0 (by omega)
    omega
  set nMax : Nat := ((Finset.range M).filter (fun n => b (k + 1) n ≤ b k n)).max' hS_ne
  have hnMax_mem : nMax ∈ (Finset.range M).filter (fun n => b (k + 1) n ≤ b k n) :=
    Finset.max'_mem _ hS_ne
  have hnMax_ge : b (k + 1) nMax ≤ b k nMax := (Finset.mem_filter.mp hnMax_mem).2
  have hnMax_gt : ∀ n : Nat, nMax + 1 ≤ n → b k n < b (k + 1) n := by
    intro n hn
    by_cases hltM : n < M
    · by_contra hle
      have hmem : n ∈ (Finset.range M).filter (fun m => b (k + 1) m ≤ b k m) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltM, by omega⟩
      have := Finset.le_max' _ n hmem
      omega
    · exact hM_neg n (by omega)
  have hn0_le_nMax : n0 ≤ nMax := by
    have hmem : n0 ∈ (Finset.range M).filter (fun m => b (k + 1) m ≤ b k m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        by_contra hge
        have := hM_neg n0 (by omega)
        omega), le_of_lt hn0_pos⟩
    exact Finset.le_max' _ n0 hmem
  set Nstar : Nat := nMax + 1
  -- Window localization of Nstar
  have hY_upper : crossingY k (Nstar - 1) ≤ y0 + C_W / (k : ℝ) ^ 3 := by
    by_contra hgt
    push Not at hgt
    have h1 := hneg_band (Nstar - 1) hgt
    have hsub : Nstar - 1 = nMax := by omega
    rw [hsub] at h1
    omega
  have hY_lower : y0 - C_W / (k : ℝ) ^ 3 ≤ crossingY k Nstar := by
    have hhalf_N : (1 / 2 : ℝ) ≤ crossingY k Nstar :=
      le_trans hn0_lo (crossingY_mono (by omega))
    by_contra hlt
    push Not at hlt
    have hposN := hpos_band Nstar hhalf_N hlt
    have hnegN := hnMax_gt Nstar le_rfl
    omega
  -- Two-term asymptotic for Nstar
  refine ⟨y0, hroot, hpos_band, hneg_band, Nstar, by omega, by simpa [Nstar] using hnMax_ge,
    hnMax_gt, hY_upper, hY_lower, ?_⟩
  -- Compare Nstar / ((pi^2/12) k^3 (k+1)) against 1 - (7/12 + 6/pi^2)/k^2
  set S : ℝ := (Real.pi ^ 2 / 12) * (k : ℝ) ^ 3 * ((k : ℝ) + 1)
  have hSpos : 0 < S := by positivity
  have hK2_div : (Real.pi ^ 2 / 12) * K ^ 2 / S = ((k : ℝ) + 1) / (k : ℝ) := by
    have hpi : Real.pi ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hkn : (k : ℝ) ≠ 0 := ne_of_gt hkpos
    have hk1n : (k : ℝ) + 1 ≠ 0 := by linarith
    unfold S K
    field_simp
  -- Express (Nstar : ℝ) / S via crossingY
  have hN_eq : (Nstar : ℝ) / S = ((k : ℝ) + 1) / (k : ℝ) * crossingY k Nstar ^ 2 := by
    rw [nat_eq_of_crossingY k Nstar (by omega), mul_div_right_comm, hK2_div]
  have hNm1_eq : ((Nstar - 1 : Nat) : ℝ) / S =
      ((k : ℝ) + 1) / (k : ℝ) * crossingY k (Nstar - 1) ^ 2 := by
    rw [nat_eq_of_crossingY k (Nstar - 1) (by omega), mul_div_right_comm, hK2_div]
  have hN_sub1 : (Nstar : ℝ) / S = ((Nstar - 1 : Nat) : ℝ) / S + 1 / S := by
    have h1 : (Nstar : ℝ) = ((Nstar - 1 : Nat) : ℝ) + 1 := by
      have : Nstar = (Nstar - 1) + 1 := by omega
      exact_mod_cast this
    rw [h1, add_div]
  -- Bounds on ((k+1)/k) * y0^2 vs ((k+1)/k) * y2^2
  set y2k : ℝ := y2 (k : ℝ) cConst
  have hy2_lo : (1 / 2 : ℝ) ≤ y2k :=
    CompCAsymp.y2_half (k : ℝ) cConst (by linarith) (le_of_lt cConst_pos) cConst_le_one
  have hy2_hi : y2k ≤ 1 := by
    unfold y2k y2
    have h1 : 1 / 12 - cConst ≤ 0 := by
      unfold cConst
      have := pi_sq_lt_sixteen
      rw [sub_nonpos, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    have h2 : (1 / 12 - cConst) / ((k : ℝ) * (k : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg h1 (by positivity)
    have h3 : 0 < 1 / (2 * (k : ℝ)) := by positivity
    linarith
  have hkratio_le : ((k : ℝ) + 1) / (k : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hkpos]; linarith
  have hkratio_pos : 0 < ((k : ℝ) + 1) / (k : ℝ) := by positivity
  -- Upper bound on Nstar / S
  have hY_upper_nonneg : 0 ≤ crossingY k (Nstar - 1) := by unfold crossingY; positivity
  have hY_upper_y2 : crossingY k (Nstar - 1) ≤ y2k + (C_W + 2) / (k : ℝ) ^ 3 := by
    linarith [hnear.2, show (C_W + 2) / (k : ℝ) ^ 3 = C_W / (k : ℝ) ^ 3 + 2 / (k : ℝ) ^ 3 by ring]
  have hY_lower_y2 : y2k - (C_W + 2) / (k : ℝ) ^ 3 ≤ crossingY k Nstar := by
    linarith [hnear.1, show (C_W + 2) / (k : ℝ) ^ 3 = C_W / (k : ℝ) ^ 3 + 2 / (k : ℝ) ^ 3 by ring]
  have hdelta_le1 : (C_W + 2) / (k : ℝ) ^ 3 ≤ 1 := by
    have hk3_ge : (16 : ℝ) ≤ (k : ℝ) ^ 3 := by
      have h20 : (20 : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hkR 3
      linarith only [h20]
    have h2 : 2 / (k : ℝ) ^ 3 ≤ 1 / 8 := by
      rw [div_le_div_iff₀ hk3pos (by norm_num)]; linarith only [hk3_ge]
    linarith only [hgap, h2, show (C_W + 2) / (k : ℝ) ^ 3 = C_W / (k : ℝ) ^ 3 + 2 / (k : ℝ) ^ 3 by ring]
  have hdelta_nonneg : 0 ≤ (C_W + 2) / (k : ℝ) ^ 3 := by positivity
  have hupper_sq : crossingY k (Nstar - 1) ^ 2 ≤ y2k ^ 2 + 3 * (C_W + 2) / (k : ℝ) ^ 3 := by
    have h1 : crossingY k (Nstar - 1) ^ 2 ≤ (y2k + (C_W + 2) / (k : ℝ) ^ 3) ^ 2 := by
      nlinarith only [hY_upper_nonneg, hY_upper_y2, hy2_lo, hdelta_nonneg]
    have h2 : ((C_W + 2) / (k : ℝ) ^ 3) ^ 2 ≤ (C_W + 2) / (k : ℝ) ^ 3 := by
      nlinarith only [hdelta_le1, hdelta_nonneg]
    have h3 : 2 * y2k * ((C_W + 2) / (k : ℝ) ^ 3) ≤ 2 * ((C_W + 2) / (k : ℝ) ^ 3) := by
      nlinarith only [hy2_hi, hdelta_nonneg]
    linarith only [h1, h2, h3, show (y2k + (C_W + 2) / (k : ℝ) ^ 3) ^ 2 =
      y2k ^ 2 + 2 * y2k * ((C_W + 2) / (k : ℝ) ^ 3) + ((C_W + 2) / (k : ℝ) ^ 3) ^ 2 by ring,
      show 3 * (C_W + 2) / (k : ℝ) ^ 3 = 3 * ((C_W + 2) / (k : ℝ) ^ 3) by ring]
  have hlower_sq : y2k ^ 2 - 2 * (C_W + 2) / (k : ℝ) ^ 3 ≤ crossingY k Nstar ^ 2 := by
    by_cases hneg : y2k - (C_W + 2) / (k : ℝ) ^ 3 ≤ 0
    · have hsq0 : 0 ≤ crossingY k Nstar ^ 2 := sq_nonneg _
      have hy2le : y2k ^ 2 ≤ 2 * ((C_W + 2) / (k : ℝ) ^ 3) := by
        nlinarith only [hneg, hy2_lo, hy2_hi, hdelta_nonneg]
      linarith only [hsq0, hy2le, show 2 * (C_W + 2) / (k : ℝ) ^ 3 = 2 * ((C_W + 2) / (k : ℝ) ^ 3) by ring]
    · push Not at hneg
      have h1 : (y2k - (C_W + 2) / (k : ℝ) ^ 3) ^ 2 ≤ crossingY k Nstar ^ 2 := by
        nlinarith only [hneg, hY_lower_y2]
      have h2 : 0 ≤ ((C_W + 2) / (k : ℝ) ^ 3) ^ 2 := sq_nonneg _
      have h3 : 2 * y2k * ((C_W + 2) / (k : ℝ) ^ 3) ≤ 2 * ((C_W + 2) / (k : ℝ) ^ 3) := by
        nlinarith only [hy2_hi, hdelta_nonneg]
      linarith only [h1, h2, h3, show (y2k - (C_W + 2) / (k : ℝ) ^ 3) ^ 2 =
        y2k ^ 2 - 2 * y2k * ((C_W + 2) / (k : ℝ) ^ 3) + ((C_W + 2) / (k : ℝ) ^ 3) ^ 2 by ring,
        show 2 * (C_W + 2) / (k : ℝ) ^ 3 = 2 * ((C_W + 2) / (k : ℝ) ^ 3) by ring]
  have h1S : 1 / S ≤ 1 / (k : ℝ) ^ 3 := by
    rw [div_le_div_iff₀ hSpos hk3pos]
    have hpi9 := pi_sq_gt_nine
    unfold S
    have h1 : (1 : ℝ) ≤ (Real.pi ^ 2 / 12) * ((k : ℝ) + 1) := by nlinarith only [hpi9, hkR]
    nlinarith only [h1, hk3pos]
  -- Compare ((k+1)/k) * y2k^2 against 1 - (7/12 + 6/pi^2)/k^2 via CompCAsymp.nstar_coeff
  have hnc := CompCAsymp.nstar_coeff (k : ℝ) cConst hkpos
  have h2c : 2 * cConst = 6 / Real.pi ^ 2 := by unfold cConst; ring
  have hnc_diff :
      |((k : ℝ) + 1) / (k : ℝ) * (y2k * y2k) -
        (1 - (7 / 12 + 6 / Real.pi ^ 2) / (k : ℝ) ^ 2)| ≤ 3 / (k : ℝ) ^ 3 := by
    have heq : ((k : ℝ) + 1) / (k : ℝ) * (y2k * y2k) -
        (1 - (7 / 12 + 6 / Real.pi ^ 2) / (k : ℝ) ^ 2) =
        (1 / 3 - cConst) / (k : ℝ) ^ 3 +
        (cConst * cConst + 5 * cConst / 6 - 11 / 144) / (k : ℝ) ^ 4 +
        (cConst * cConst - cConst / 6 + 1 / 144) / (k : ℝ) ^ 5 := by
      rw [hnc, ← h2c]
      ring
    rw [heq]
    have hc0 := cConst_pos
    have hc1 := cConst_le_one
    have hA : |(1 / 3 - cConst) / (k : ℝ) ^ 3| ≤ 1 / (k : ℝ) ^ 3 := by
      rw [abs_div, abs_of_pos hk3pos]
      apply div_le_div_of_nonneg_right _ (le_of_lt hk3pos)
      rw [abs_le]; constructor <;> linarith only [hc0, hc1]
    have hB : |(cConst * cConst + 5 * cConst / 6 - 11 / 144) / (k : ℝ) ^ 4| ≤ 1 / (k : ℝ) ^ 3 := by
      have hk4 : (0 : ℝ) < (k : ℝ) ^ 4 := by positivity
      rw [abs_div, abs_of_pos hk4, div_le_div_iff₀ hk4 hk3pos]
      have habs : |cConst * cConst + 5 * cConst / 6 - 11 / 144| ≤ 2 := by
        rw [abs_le]; constructor <;> nlinarith only [hc0, hc1]
      have hk4eq : (k : ℝ) ^ 4 = (k : ℝ) ^ 3 * (k : ℝ) := by ring
      nlinarith only [habs, hkR, hk3pos, hk4eq]
    have hC : |(cConst * cConst - cConst / 6 + 1 / 144) / (k : ℝ) ^ 5| ≤ 1 / (k : ℝ) ^ 3 := by
      have hk5p : (0 : ℝ) < (k : ℝ) ^ 5 := by positivity
      rw [abs_div, abs_of_pos hk5p, div_le_div_iff₀ hk5p hk3pos]
      have habs : |cConst * cConst - cConst / 6 + 1 / 144| ≤ 2 := by
        rw [abs_le]; constructor <;> nlinarith only [hc0, hc1]
      have hk5eq : (k : ℝ) ^ 5 = (k : ℝ) ^ 3 * ((k : ℝ) * (k : ℝ)) := by ring
      have hk2ge : (400 : ℝ) ≤ (k : ℝ) * (k : ℝ) := by nlinarith only [hkR]
      nlinarith only [habs, hk2ge, hk3pos, hk5eq]
    have htri := abs_add_le ((1 / 3 - cConst) / (k : ℝ) ^ 3 +
      (cConst * cConst + 5 * cConst / 6 - 11 / 144) / (k : ℝ) ^ 4)
      ((cConst * cConst - cConst / 6 + 1 / 144) / (k : ℝ) ^ 5)
    have htri2 := abs_add_le ((1 / 3 - cConst) / (k : ℝ) ^ 3)
      ((cConst * cConst + 5 * cConst / 6 - 11 / 144) / (k : ℝ) ^ 4)
    linarith only [htri, htri2, hA, hB, hC,
      show 3 / (k : ℝ) ^ 3 = 1 / (k : ℝ) ^ 3 + 1 / (k : ℝ) ^ 3 + 1 / (k : ℝ) ^ 3 by ring]
  have hnc_lo := (abs_le.mp hnc_diff).1
  have hnc_hi := (abs_le.mp hnc_diff).2
  have hy2sq : y2k * y2k = y2k ^ 2 := by ring
  rw [hy2sq] at hnc_lo hnc_hi
  rw [abs_le]
  constructor
  · have h1 : ((k : ℝ) + 1) / (k : ℝ) * (y2k ^ 2 - 2 * (C_W + 2) / (k : ℝ) ^ 3) ≤ (Nstar : ℝ) / S := by
      rw [hN_eq]
      exact mul_le_mul_of_nonneg_left hlower_sq (le_of_lt hkratio_pos)
    have h2 : ((k : ℝ) + 1) / (k : ℝ) * (2 * (C_W + 2) / (k : ℝ) ^ 3) ≤
        4 * (C_W + 2) / (k : ℝ) ^ 3 := by
      have hnn : 0 ≤ 2 * (C_W + 2) / (k : ℝ) ^ 3 := by positivity
      nlinarith only [hkratio_le, hnn,
        show 4 * (C_W + 2) / (k : ℝ) ^ 3 = 2 * (2 * (C_W + 2) / (k : ℝ) ^ 3) by ring]
    have hCN : (4 * (C_W + 2) + 3) / (k : ℝ) ^ 3 ≤ C_N / (k : ℝ) ^ 3 := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hk3pos)
      unfold C_N; linarith only [hCWpos]
    have hnegCN : -(C_N / (k : ℝ) ^ 3) = -C_N / (k : ℝ) ^ 3 := by ring
    linarith only [h1, h2, hCN, hnegCN, hnc_lo,
      show ((k : ℝ) + 1) / (k : ℝ) * (y2k ^ 2 - 2 * (C_W + 2) / (k : ℝ) ^ 3) =
        ((k : ℝ) + 1) / (k : ℝ) * y2k ^ 2 - ((k : ℝ) + 1) / (k : ℝ) * (2 * (C_W + 2) / (k : ℝ) ^ 3) by ring,
      show (4 * (C_W + 2) + 3) / (k : ℝ) ^ 3 =
        4 * (C_W + 2) / (k : ℝ) ^ 3 + 3 / (k : ℝ) ^ 3 by ring]
  · have h1 : (Nstar : ℝ) / S ≤
        ((k : ℝ) + 1) / (k : ℝ) * (y2k ^ 2 + 3 * (C_W + 2) / (k : ℝ) ^ 3) + 1 / S := by
      rw [hN_sub1, hNm1_eq]
      linarith only [mul_le_mul_of_nonneg_left hupper_sq (le_of_lt hkratio_pos)]
    have h2 : ((k : ℝ) + 1) / (k : ℝ) * (3 * (C_W + 2) / (k : ℝ) ^ 3) ≤
        6 * (C_W + 2) / (k : ℝ) ^ 3 := by
      have hnn : 0 ≤ 3 * (C_W + 2) / (k : ℝ) ^ 3 := by positivity
      nlinarith only [hkratio_le, hnn,
        show 6 * (C_W + 2) / (k : ℝ) ^ 3 = 2 * (3 * (C_W + 2) / (k : ℝ) ^ 3) by ring]
    have hCN : (6 * (C_W + 2) + 4) / (k : ℝ) ^ 3 ≤ C_N / (k : ℝ) ^ 3 := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hk3pos)
      unfold C_N; linarith only [hCWpos]
    linarith only [h1, h2, h1S, hCN, hnc_hi,
      show ((k : ℝ) + 1) / (k : ℝ) * (y2k ^ 2 + 3 * (C_W + 2) / (k : ℝ) ^ 3) =
        ((k : ℝ) + 1) / (k : ℝ) * y2k ^ 2 + ((k : ℝ) + 1) / (k : ℝ) * (3 * (C_W + 2) / (k : ℝ) ^ 3) by ring,
      show (6 * (C_W + 2) + 4) / (k : ℝ) ^ 3 =
        6 * (C_W + 2) / (k : ℝ) ^ 3 + 3 / (k : ℝ) ^ 3 + 1 / (k : ℝ) ^ 3 by ring]

end OddPartHooksQuZangConjectureFails.CompCAsympRoot
