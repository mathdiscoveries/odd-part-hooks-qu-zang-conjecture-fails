/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.CompCAsympRatio
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Generating function, Fourier extraction, Euler–Maclaurin and minor-arc bound (`CompCAsympGF`)

Establishes the four analytic ingredients for the generating function
`P_cplx x := ∑' n, (Spec.qodd n : ℂ) * x ^ n` on `‖x‖ < 1`:
1. **Euler product identity**: `∏_{m < N} (1 + x^{m+1}) → P_cplx x` as `N → ∞`, proved directly
   from `Series.partFPS_remove_list` and finite telescoping; hence
   `P_cplx (Complex.exp (-z)) = Complex.exp (logP z)` for `0 < z.re`, where
   `logP z := ∑' m, Complex.log (1 + Complex.exp (-(m + 1) * z))`.
2. **Fourier coefficient extraction** on `[-π, π]`, at any `t > 0`, for `qodd n` and `Qsum n`; for
   `n ≥ 1` also for `qodd n - qodd (n - 1)`; and for `k, n ≥ 1`, given the marked-row convolution
   identities for `b(k, n)` and `b(k + 1, n)`, for the coefficient of `x^n` in
   `P_cplx x * deltaK k x`. Here `deltaK k` subtracts the odd-index terms `DaC k`, `DeC k`, `DfC k`
   at every `k`; for odd `k ≥ 3` they are the Laurent terms of `R_k - R_{k+1}` at `1`, and the
   coefficient is the Laurent remainder `Err_k(n)` of `b(k, n) - b(k + 1, n)`.
3. **First-order Euler–Maclaurin asymptotic** (trapezoid rule + `hasSum_zeta_two`):
   `‖logP z - (π^2 / (12 * z) - Real.log 2 / 2)‖ ≤ ‖z‖` on `0 < z.re`, `|z.im| ≤ z.re`.
4. **Elementary minor-arc bound** (Dirichlet kernel + Jordan inequality):
   `‖P_cplx (Complex.exp (-t + I * θ))‖ ≤ (P_cplx (Complex.exp (-t))).re * exp (-min (θ^2 / t^3) (1 / t) / 20000)`
   for `0 < t ≤ 1/10`, `|θ| ≤ π`.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace OddPartHooksQuZangConjectureFails.CompCAsympGF

open OddPartHooksQuZangConjectureFails
open OddPartHooksQuZangConjectureFails.Series
open OddPartHooksQuZangConjectureFails.CompCAsympGrid
open OddPartHooksQuZangConjectureFails.CompCAsympRatio
open Finset Filter MeasureTheory Topology

/-! ## Section 1: Generating function `P_cplx` and Euler product identity -/

private lemma gen_eq_series : ∀ f n m, Spec.gen f n m = OddPartHooksQuZangConjectureFails.gen f n m
  | f, 0, _ => by cases f <;> rfl
  | 0, _ + 1, _ => rfl
  | f + 1, n + 1, m => by
    unfold Spec.gen OddPartHooksQuZangConjectureFails.gen
    congr 1; funext a; rw [gen_eq_series f (n + 1 - a) a]

lemma qodd_eq_oddPartsFPS (n : Nat) : (Spec.qodd n : Int) = oddPartsFPS n := by
  rw [oddPartsFPS_eq]
  unfold Spec.qodd Spec.oddParts OddPartHooksQuZangConjectureFails.oddParts
  rw [gen_eq_series]

/-- Every `n` has at least one odd-part partition (`[1, …, 1]`), so `1 ≤ Spec.qodd n`. -/
theorem qodd_pos (n : Nat) : 0 < Spec.qodd n := by
  have h1 : (Spec.qodd n : Int) = oddPartsFPS n := qodd_eq_oddPartsFPS n
  have hmem : List.replicate n 1 ∈ partsList isOddB n n n := by
    rw [mem_partsList_top]
    refine ⟨?_, fun x hx => ?_, by simp⟩
    · rw [List.pairwise_replicate]; exact Or.inr le_rfl
    · have hx1 : x = 1 := List.eq_of_mem_replicate hx
      subst hx1; exact ⟨le_rfl, rfl⟩
  have hpos : 0 < (partsList isOddB n n n).length := List.length_pos_of_mem hmem
  have h2 : (Spec.qodd n : Int) = ((partsList isOddB n n n).length : Int) := h1
  omega

/-- Finite odd-parts generating function `partFPS (oddLtB (2 * N))` equals iterated `div1Minus`. -/
private lemma partFPS_oddLt_eq_foldr (N : Nat) :
    partFPS (oddLtB (2 * N)) =
      ((List.range N).map (fun j => 2 * j + 1)).foldr div1Minus oneFPS := by
  have hrem := partFPS_remove_list (P := oddLtB (2 * N)) ((List.range N).map (fun j => 2 * j + 1))
    (by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a _ b _ h; omega)
    (by
      intro a ha
      rw [List.mem_map] at ha
      rcases ha with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      refine ⟨by omega, ?_⟩
      unfold oddLtB
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      omega)
  have hzero : partFPS (fun x => oddLtB (2 * N) x && !decide (x ∈ (List.range N).map (fun j => 2 * j + 1))) =
      oneFPS := by
    funext n
    have hcongr : (fun x => oddLtB (2 * N) x && !decide (x ∈ (List.range N).map (fun j => 2 * j + 1))) =
        fun _ => false := by
      funext a
      by_cases hodd : oddLtB (2 * N) a = true
      · unfold oddLtB at hodd
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hodd
        have hmem : a ∈ (List.range N).map (fun j => 2 * j + 1) := by
          rw [List.mem_map]
          exact ⟨a / 2, List.mem_range.mpr (by omega), by omega⟩
        simp [oddLtB, hodd, hmem]
      · simp [Bool.eq_false_iff.mpr hodd]
    rw [partFPS_congr (fun a => congrFun hcongr a)]
    cases n with
    | zero => rfl
    | succ m =>
      unfold partFPS oneFPS
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hemp : partsList (fun _ => false) (m + 1) (m + 1) (m + 1) = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro l hl
        rw [mem_partsList_top] at hl
        cases l with
        | nil => simp at hl
        | cons x xs =>
          have := (hl.2.1 x List.mem_cons_self).2
          simp at this
      rw [hemp]; rfl
  rw [hrem, hzero]

private lemma partFPS_oddLt_nonneg (N n : Nat) : 0 ≤ partFPS (oddLtB (2 * N)) n :=
  Int.natCast_nonneg _

private lemma partFPS_oddLt_le_qodd (N n : Nat) :
    partFPS (oddLtB (2 * N)) n ≤ (Spec.qodd n : Int) := by
  rw [qodd_eq_oddPartsFPS]
  unfold oddPartsFPS partFPS
  have hsub : ∀ l ∈ partsList (oddLtB (2 * N)) n n n, l ∈ partsList isOddB n n n := by
    intro l hl
    rw [mem_partsList_top] at hl ⊢
    refine ⟨hl.1, fun x hx => ?_, hl.2.2⟩
    have h := hl.2.1 x hx
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    unfold oddLtB at h2
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
    unfold isOddB; simp [h2.1]
  have hcard : (partsList (oddLtB (2 * N)) n n n).toFinset.card ≤
      (partsList isOddB n n n).toFinset.card := by
    apply Finset.card_le_card
    intro l hl
    rw [List.mem_toFinset] at hl ⊢
    exact hsub l hl
  rw [List.toFinset_card_of_nodup (nodup_partsList (oddLtB (2 * N)) n n n),
    List.toFinset_card_of_nodup (nodup_partsList isOddB n n n)] at hcard
  exact_mod_cast hcard

private lemma partFPS_oddLt_eq_qodd_of_lt {N n : Nat} (hn : n < 2 * N) :
    partFPS (oddLtB (2 * N)) n = (Spec.qodd n : Int) := by
  rw [qodd_eq_oddPartsFPS]
  unfold oddPartsFPS partFPS
  have hiff : ∀ l, l ∈ partsList (oddLtB (2 * N)) n n n ↔ l ∈ partsList isOddB n n n := by
    intro l
    rw [mem_partsList_top, mem_partsList_top]
    constructor
    · rintro ⟨hpw, hall, hsum⟩
      refine ⟨hpw, fun x hx => ?_, hsum⟩
      have h := hall x hx
      unfold oddLtB at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      exact ⟨h.1, by unfold isOddB; simp [h.2.1]⟩
    · rintro ⟨hpw, hall, hsum⟩
      refine ⟨hpw, fun x hx => ?_, hsum⟩
      have h := hall x hx
      have hxle : x ≤ l.sum := List.le_sum_of_mem hx
      refine ⟨h.1, ?_⟩
      unfold isOddB at h
      unfold oddLtB
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      simp only [beq_iff_eq] at h
      exact ⟨h.2, by omega⟩
  have hcard : (partsList (oddLtB (2 * N)) n n n).toFinset = (partsList isOddB n n n).toFinset := by
    ext l; simp only [List.mem_toFinset]; exact hiff l
  have hlen := congrArg Finset.card hcard
  rw [List.toFinset_card_of_nodup (nodup_partsList (oddLtB (2 * N)) n n n),
    List.toFinset_card_of_nodup (nodup_partsList isOddB n n n)] at hlen
  exact_mod_cast hlen

/-- Cauchy product for `div1Minus`: if `∑ ‖f n * x^n‖` is summable and `1 ≤ a`, `‖x‖ < 1`,
then `∑ (div1Minus a f n) * x^n` is absolutely summable with sum `(∑ f n * x^n) / (1 - x^a)`. -/
private lemma hasSum_div1Minus {a : Nat} (ha : 1 ≤ a) {f : FPS} {x V : ℂ} (hx : ‖x‖ < 1)
    (hfn : Summable (fun n => ‖(f n : ℂ) * x ^ n‖))
    (hf : HasSum (fun n => (f n : ℂ) * x ^ n) V) :
    Summable (fun n => ‖(div1Minus a f n : ℂ) * x ^ n‖) ∧
    HasSum (fun n => (div1Minus a f n : ℂ) * x ^ n) (V / (1 - x ^ a)) := by
  have hxa : ‖x ^ a‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx (by omega)
  let g : Nat → ℂ := fun n => (geomFPS a n : ℂ) * x ^ n
  have hg_norm : Summable (fun n => ‖g n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (norm_nonneg x) hx)
    unfold g geomFPS
    rw [norm_mul, norm_pow]
    split_ifs
    · simp
    · simp
  have hg_sum : HasSum g ((1 - x ^ a)⁻¹) := by
    have hgeo := hasSum_geometric_of_norm_lt_one hxa
    let emb : Nat → Nat := fun j => j * a
    have hemb : Function.Injective emb := by
      intro j1 j2 h; dsimp only [emb] at h; exact Nat.eq_of_mul_eq_mul_right (by omega) h
    rw [← hemb.hasSum_iff]
    · refine hgeo.congr_fun fun j => ?_
      simp only [Function.comp_apply, g, emb, geomFPS, ha, true_and, Nat.dvd_mul_left, ↓reduceIte,
        Int.cast_one, one_mul]
      rw [← pow_mul, mul_comm a j]
    · intro n hn
      unfold g geomFPS
      have hndvd : ¬ (a ∣ n) := by
        rintro ⟨k, rfl⟩; apply hn; exact ⟨k, by dsimp only [emb]; ring⟩
      simp [hndvd]
  have hcauchy_norm := summable_norm_sum_mul_range_of_summable_norm hg_norm hfn
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hg_norm hfn
  rw [hg_sum.tsum_eq, hf.tsum_eq] at hcauchy
  have hterm : ∀ n, ∑ k ∈ range (n + 1), g k * ((f (n - k) : ℂ) * x ^ (n - k)) =
      (div1Minus a f n : ℂ) * x ^ n := by
    intro n
    unfold div1Minus mulFPS
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    unfold g
    have hpow : x ^ k * x ^ (n - k) = x ^ n := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    calc ((geomFPS a k : ℂ) * x ^ k) * ((f (n - k) : ℂ) * x ^ (n - k))
        = (geomFPS a k : ℂ) * (f (n - k) : ℂ) * (x ^ k * x ^ (n - k)) := by ring
      _ = (geomFPS a k : ℂ) * (f (n - k) : ℂ) * x ^ n := by rw [hpow]
  constructor
  · exact hcauchy_norm.congr fun n => by rw [hterm n]
  · rw [div_eq_mul_inv, mul_comm]
    exact hcauchy.congr_fun fun n => (hterm n).symm

private lemma hasSum_foldr_div1Minus (S : List Nat) (hS : ∀ a ∈ S, 1 ≤ a) {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun n => ‖(S.foldr div1Minus oneFPS n : ℂ) * x ^ n‖) ∧
    HasSum (fun n => (S.foldr div1Minus oneFPS n : ℂ) * x ^ n)
      ((S.map (fun a => (1 - x ^ a)⁻¹)).prod) := by
  induction S with
  | nil =>
    simp only [List.foldr_nil, List.map_nil, List.prod_nil]
    have h1 : HasSum (fun n : Nat => (oneFPS n : ℂ) * x ^ n) 1 := by
      have := hasSum_ite_eq (0 : Nat) (1 : ℂ)
      refine this.congr_fun fun n => ?_
      unfold oneFPS; split_ifs with h <;> simp [h]
    refine ⟨?_, h1⟩
    have := (hasSum_ite_eq (0 : Nat) (1 : ℝ)).summable
    refine this.congr fun n => ?_
    unfold oneFPS; split_ifs with h <;> simp [h]
  | cons a rest ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    have ha : 1 ≤ a := hS a List.mem_cons_self
    have hrest := ih (fun b hb => hS b (List.mem_cons_of_mem a hb))
    have hstep := hasSum_div1Minus ha hx hrest.1 hrest.2
    refine ⟨hstep.1, ?_⟩
    rw [div_eq_mul_inv, mul_comm] at hstep
    exact hstep.2

lemma hasSum_partFPS_oddLt (N : Nat) {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun n => ‖(partFPS (oddLtB (2 * N)) n : ℂ) * x ^ n‖) ∧
    HasSum (fun n => (partFPS (oddLtB (2 * N)) n : ℂ) * x ^ n)
      (∏ j ∈ range N, (1 - x ^ (2 * j + 1))⁻¹) := by
  have hprod : (((List.range N).map (fun j => 2 * j + 1)).map (fun a => (1 - x ^ a)⁻¹)).prod =
      ∏ j ∈ range N, (1 - x ^ (2 * j + 1))⁻¹ := by
    rw [List.map_map]
    induction N with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.prod_append, Finset.prod_range_succ, ih]
      simp [Function.comp_def]
  rw [partFPS_oddLt_eq_foldr N]
  have h := hasSum_foldr_div1Minus ((List.range N).map (fun j => 2 * j + 1))
    (by intro a ha; rw [List.mem_map] at ha; rcases ha with ⟨j, _, rfl⟩; omega) hx
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rwa [hprod] at h2

/-- Absolute summability of `∑ (qodd n : ℂ) * x^n` on `‖x‖ < 1`. -/
theorem summable_qodd_norm {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun n : Nat => (Spec.qodd n : ℝ) * ‖x‖ ^ n) := by
  set r := ‖x‖
  have hr0 : 0 ≤ r := norm_nonneg x
  have hr1 : r < 1 := hx
  -- Uniform upper bound on partial sums ∑_{n < M} qodd n * r^n ≤ exp (2 / (1 - r)^2)
  have hbound : ∀ M : Nat, ∑ n ∈ range M, (Spec.qodd n : ℝ) * r ^ n ≤ Real.exp (1 / (1 - r) ^ 2) := by
    intro M
    have h1 : ∑ n ∈ range M, (Spec.qodd n : ℝ) * r ^ n =
        ∑ n ∈ range M, (partFPS (oddLtB (2 * M)) n : ℝ) * r ^ n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_range] at hn
      have heq := partFPS_oddLt_eq_qodd_of_lt (N := M) (n := n) (by omega)
      have heqR : (partFPS (oddLtB (2 * M)) n : ℝ) = (Spec.qodd n : ℝ) := by exact_mod_cast heq
      rw [heqR]
    rw [h1]
    have hhs := (hasSum_partFPS_oddLt M (x := (r : ℂ)) (by simpa [r, abs_of_nonneg hr0] using hr1)).2
    have hre := Complex.reCLM.hasSum hhs
    have hre_term : ∀ n, ((partFPS (oddLtB (2 * M)) n : ℂ) * (r : ℂ) ^ n).re =
        (partFPS (oddLtB (2 * M)) n : ℝ) * r ^ n := by
      intro n
      have : (partFPS (oddLtB (2 * M)) n : ℂ) * (r : ℂ) ^ n =
          (((partFPS (oddLtB (2 * M)) n : ℝ) * r ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hre_prod : (∏ j ∈ range M, (1 - (r : ℂ) ^ (2 * j + 1))⁻¹).re =
        ∏ j ∈ range M, (1 - r ^ (2 * j + 1))⁻¹ := by
      have : (∏ j ∈ range M, (1 - (r : ℂ) ^ (2 * j + 1))⁻¹) =
          (((∏ j ∈ range M, (1 - r ^ (2 * j + 1))⁻¹ : ℝ) : ℂ)) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hhsR : HasSum (fun n => (partFPS (oddLtB (2 * M)) n : ℝ) * r ^ n)
        (∏ j ∈ range M, (1 - r ^ (2 * j + 1))⁻¹) := by
      rw [← hre_prod]
      exact hre.congr_fun fun n => (hre_term n).symm
    have hsum_le : ∑ n ∈ range M, (partFPS (oddLtB (2 * M)) n : ℝ) * r ^ n ≤
        ∏ j ∈ range M, (1 - r ^ (2 * j + 1))⁻¹ :=
      (hhsR.summable.sum_le_tsum (range M) fun n _ =>
        mul_nonneg (by exact_mod_cast partFPS_oddLt_nonneg M n) (pow_nonneg hr0 n)).trans_eq hhsR.tsum_eq
    -- Bound each factor (1 - r^(2j+1))⁻¹ ≤ exp (r^(2j+1) / (1 - r))
    have hprod_le : ∏ j ∈ range M, (1 - r ^ (2 * j + 1))⁻¹ ≤ Real.exp (1 / (1 - r) ^ 2) := by
      have hfac : ∀ j ∈ range M, (1 - r ^ (2 * j + 1))⁻¹ ≤ Real.exp (r ^ j / (1 - r)) := by
        intro j _
        have hrj : r ^ (2 * j + 1) ≤ r ^ j := pow_le_pow_of_le_one hr0 (le_of_lt hr1) (by omega)
        have hpos : 0 < 1 - r ^ (2 * j + 1) := by
          have : r ^ (2 * j + 1) < 1 := pow_lt_one₀ hr0 hr1 (by omega)
          linarith
        have hpos1 : 0 < 1 - r := by linarith
        have hge : 1 - r ≤ 1 - r ^ (2 * j + 1) := by
          have : r ^ (2 * j + 1) ≤ r := by
            calc r ^ (2 * j + 1) ≤ r ^ 1 := pow_le_pow_of_le_one hr0 (le_of_lt hr1) (by omega)
              _ = r := pow_one r
          linarith
        have hinv : (1 - r ^ (2 * j + 1))⁻¹ ≤ 1 + r ^ j / (1 - r) := by
          have hident : (1 - r ^ (2 * j + 1))⁻¹ = 1 + r ^ (2 * j + 1) / (1 - r ^ (2 * j + 1)) := by
            field_simp; ring
          rw [hident]
          have hdiv : r ^ (2 * j + 1) / (1 - r ^ (2 * j + 1)) ≤ r ^ j / (1 - r) :=
            div_le_div₀ (pow_nonneg hr0 j) hrj hpos1 hge
          linarith
        exact le_trans hinv (by linarith [Real.add_one_le_exp (r ^ j / (1 - r))])
      calc ∏ j ∈ range M, (1 - r ^ (2 * j + 1))⁻¹
          ≤ ∏ j ∈ range M, Real.exp (r ^ j / (1 - r)) :=
            Finset.prod_le_prod₀ (fun j _ => by
              have : r ^ (2 * j + 1) < 1 := pow_lt_one₀ hr0 hr1 (by omega)
              exact inv_nonneg.mpr (by linarith)) hfac
        _ = Real.exp (∑ j ∈ range M, r ^ j / (1 - r)) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (1 / (1 - r) ^ 2) := by
            apply Real.exp_le_exp.mpr
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
            have hgeo : ∑ j ∈ range M, r ^ j ≤ (1 - r)⁻¹ := by
              rw [geom_sum_eq (ne_of_lt hr1)]
              have hpos1 : 0 < 1 - r := by linarith
              have hrne : r - 1 ≠ 0 := by linarith
              have hrM : 0 ≤ r ^ M := pow_nonneg hr0 M
              rw [show (r ^ M - 1) / (r - 1) = (1 - r ^ M) / (1 - r) by field_simp; ring,
                div_le_iff₀ hpos1, inv_mul_cancel₀ (ne_of_gt hpos1)]
              linarith
            have h1 : (∑ j ∈ range M, r ^ j) * (1 - r)⁻¹ ≤ (1 - r)⁻¹ * (1 - r)⁻¹ :=
              mul_le_mul_of_nonneg_right hgeo (inv_nonneg.mpr (by linarith))
            have hpos1 : 0 < 1 - r := by linarith
            calc (∑ j ∈ range M, r ^ j) * (1 - r)⁻¹ ≤ (1 - r)⁻¹ * (1 - r)⁻¹ := h1
              _ = 1 / (1 - r) ^ 2 := by field_simp
    exact le_trans hsum_le hprod_le
  exact summable_of_sum_range_le (fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 n)) hbound

theorem summable_qodd_pow {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun n : Nat => (Spec.qodd n : ℂ) * x ^ n) := by
  refine Summable.of_norm ((summable_qodd_norm hx).congr fun n => ?_)
  rw [norm_mul, Complex.norm_natCast, norm_pow]

/-- Complex odd-parts generating function `P(x) = ∑' n, q(n) x^n` for `‖x‖ < 1`. -/
noncomputable def P_cplx (x : ℂ) : ℂ := ∑' n : Nat, (Spec.qodd n : ℂ) * x ^ n

theorem hasSum_P_cplx {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : Nat => (Spec.qodd n : ℂ) * x ^ n) (P_cplx x) :=
  (summable_qodd_pow hx).hasSum

/-- Finite telescoping identity:
`∏_{m < N} (1 + x^{m+1}) * ∏_{j < N} (1 - x^{2j+1}) = ∏_{m ∈ Ico N (2N)} (1 - x^{m+1})`. -/
private lemma euler_finite_telescope (N : Nat) (x : ℂ) :
    (∏ m ∈ range N, (1 + x ^ (m + 1))) * (∏ j ∈ range N, (1 - x ^ (2 * j + 1))) =
      ∏ m ∈ Ico N (2 * N), (1 - x ^ (m + 1)) := by
  -- Multiply both sides by ∏_{m < N} (1 - x^{m+1})? Better: direct induction on N!
  induction N with
  | zero => simp
  | succ N ih =>
    -- LHS_{N+1} = LHS_N * (1 + x^{N+1}) * (1 - x^{2N+1})
    --           = (∏_{m ∈ Ico N (2N)} (1 - x^{m+1})) * (1 + x^{N+1}) * (1 - x^{2N+1})
    -- Note first term of Ico N (2N) is m = N (factor 1 - x^{N+1}), and (1 - x^{N+1})*(1 + x^{N+1}) = 1 - x^{2N+2}!
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hL : (∏ m ∈ range N, (1 + x ^ (m + 1))) * (1 + x ^ (N + 1)) *
        ((∏ j ∈ range N, (1 - x ^ (2 * j + 1))) * (1 - x ^ (2 * N + 1))) =
        ((∏ m ∈ range N, (1 + x ^ (m + 1))) * (∏ j ∈ range N, (1 - x ^ (2 * j + 1)))) *
          ((1 + x ^ (N + 1)) * (1 - x ^ (2 * N + 1))) := by ring
    rw [hL, ih]
    cases N with
    | zero =>
      simp only [Nat.mul_zero, Finset.Ico_self, prod_empty, one_mul, Nat.zero_add, pow_one]
      have hico : Ico 1 2 = {1} := by decide
      rw [hico, prod_singleton]; ring
    | succ M =>
      have hfirst : Ico (M + 1) (2 * (M + 1)) = insert (M + 1) (Ico (M + 2) (2 * (M + 1))) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : M + 1 ∉ Ico (M + 2) (2 * (M + 1)) := by simp [Finset.mem_Ico]
      rw [hfirst, Finset.prod_insert hnotmem]
      have hrhs : Ico (M + 2) (2 * (M + 2)) =
          insert (2 * M + 3) (insert (2 * M + 2) (Ico (M + 2) (2 * (M + 1)))) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [show M + 1 + 1 = M + 2 by omega, hrhs,
        Finset.prod_insert (by simp [Finset.mem_Ico]; omega),
        Finset.prod_insert (by simp [Finset.mem_Ico]; omega)]
      have hsq : (1 - x ^ (M + 1 + 1)) * (1 + x ^ (M + 1 + 1)) = 1 - x ^ (2 * M + 3 + 1) := by
        rw [show 2 * M + 3 + 1 = (M + 2) + (M + 2) by omega, pow_add]; ring
      have hodd : 2 * (M + 1) + 1 = 2 * M + 2 + 1 := by omega
      rw [hodd]
      linear_combination (∏ m ∈ Ico (M + 2) (2 * (M + 1)), (1 - x ^ (m + 1))) * (1 - x ^ (2 * M + 2 + 1)) * hsq

/-- Perturbation bound for a product of factors `1 + a_k`: `‖∏_{k ∈ s} (1 + a_k) - 1‖ ≤ exp(∑ ‖a_k‖) - 1`. -/
private lemma norm_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖(∏ k ∈ s, (1 + a k)) - 1‖ ≤ Real.exp (∑ k ∈ s, ‖a k‖) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Real.exp_add]
    set P := ∏ k ∈ s, (1 + a k)
    set S := ∑ k ∈ s, ‖a k‖
    have hP_sub : (1 + a i) * P - 1 = (P - 1) + a i + a i * (P - 1) := by ring
    rw [hP_sub]
    have h1 := norm_add_le ((P - 1) + a i) (a i * (P - 1))
    have h2 := norm_add_le (P - 1) (a i)
    have h3 : ‖a i * (P - 1)‖ = ‖a i‖ * ‖P - 1‖ := norm_mul _ _
    have hmul : ‖a i‖ * ‖P - 1‖ ≤ ‖a i‖ * (Real.exp S - 1) :=
      mul_le_mul_of_nonneg_left ih (norm_nonneg _)
    have hexp : 1 + ‖a i‖ ≤ Real.exp ‖a i‖ := by linarith [Real.add_one_le_exp ‖a i‖]
    have hexpS : 1 ≤ Real.exp S := Real.one_le_exp (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hcalc : (Real.exp S - 1) + ‖a i‖ + ‖a i‖ * (Real.exp S - 1) = (1 + ‖a i‖) * Real.exp S - 1 := by ring
    nlinarith [Real.exp_pos S]

/-- Euler product limit: `∏_{m < N} (1 + x^{m+1}) → P_cplx x` as `N → ∞` for `‖x‖ < 1`. -/
theorem tendsto_euler_prod_P_cplx {x : ℂ} (hx : ‖x‖ < 1) :
    Tendsto (fun N : Nat => ∏ m ∈ range N, (1 + x ^ (m + 1))) atTop (nhds (P_cplx x)) := by
  -- Step 1: ∏_{j < N} (1 - x^{2j+1})⁻¹ → P_cplx x
  have hodd_lim : Tendsto (fun N : Nat => ∏ j ∈ range N, (1 - x ^ (2 * j + 1))⁻¹) atTop (nhds (P_cplx x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsum := summable_qodd_norm hx
    have htail : Tendsto (fun N : Nat => ∑' n : Nat, (Spec.qodd (n + 2 * N) : ℝ) * ‖x‖ ^ (n + 2 * N))
        atTop (nhds 0) := by
      -- Use partial sums tendsto tsum instead: ∑_{n ≥ 2N} = (∑' n) - ∑_{n < 2N}
      have hps := hsum.hasSum.tendsto_sum_nat
      have h2 := hps.comp (tendsto_atTop_atTop_of_monotone (f := fun N : Nat => 2 * N)
        (fun _ _ h => by dsimp only; omega) (fun b => ⟨b, by omega⟩))
      have hsub : Tendsto (fun N => (∑' n, (Spec.qodd n : ℝ) * ‖x‖ ^ n) -
          ∑ n ∈ range (2 * N), (Spec.qodd n : ℝ) * ‖x‖ ^ n) atTop (nhds 0) := by
        have h3 := (tendsto_const_nhds (x := ∑' n, (Spec.qodd n : ℝ) * ‖x‖ ^ n)).sub h2
        simp only [Function.comp_apply, sub_self] at h3
        exact h3
      refine hsub.congr fun N => ?_
      have hadd := hsum.sum_add_tsum_nat_add (2 * N)
      linarith
    rw [Metric.tendsto_atTop] at htail
    obtain ⟨N0, hN0⟩ := htail ε hε
    refine ⟨N0, fun N hN => ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hpart := hasSum_partFPS_oddLt N hx
    have hdiff : P_cplx x - ∏ j ∈ range N, (1 - x ^ (2 * j + 1))⁻¹ =
        ∑' n : Nat, (((Spec.qodd n : Int) - partFPS (oddLtB (2 * N)) n : Int) : ℂ) * x ^ n := by
      rw [← hpart.2.tsum_eq, P_cplx, ← (summable_qodd_pow hx).tsum_sub hpart.1.of_norm]
      congr 1; funext n; push_cast; ring
    rw [hdiff]
    have hnorm_sum : Summable (fun n : Nat =>
        ‖(((Spec.qodd n : Int) - partFPS (oddLtB (2 * N)) n : Int) : ℂ) * x ^ n‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum
      rw [norm_mul, Complex.norm_intCast, norm_pow]
      have hle1 : partFPS (oddLtB (2 * N)) n ≤ (Spec.qodd n : Int) := partFPS_oddLt_le_qodd N n
      have hge0 : 0 ≤ partFPS (oddLtB (2 * N)) n := partFPS_oddLt_nonneg N n
      have hcast : (((Spec.qodd n : Int) - partFPS (oddLtB (2 * N)) n : Int) : ℝ) =
          (Spec.qodd n : ℝ) - (partFPS (oddLtB (2 * N)) n : ℝ) := by push_cast; rfl
      rw [hcast]
      have habs : |(Spec.qodd n : ℝ) - (partFPS (oddLtB (2 * N)) n : ℝ)| ≤ (Spec.qodd n : ℝ) := by
        have h1 : (0 : ℝ) ≤ (Spec.qodd n : ℝ) - (partFPS (oddLtB (2 * N)) n : ℝ) := by
          exact_mod_cast (show 0 ≤ (Spec.qodd n : Int) - partFPS (oddLtB (2 * N)) n by omega)
        have h2 : (0 : ℝ) ≤ (partFPS (oddLtB (2 * N)) n : ℝ) := by exact_mod_cast hge0
        rw [abs_of_nonneg h1]; linarith
      exact mul_le_mul_of_nonneg_right habs (pow_nonneg (norm_nonneg x) n)
    have hle_tsum : ‖∑' n : Nat, (((Spec.qodd n : Int) - partFPS (oddLtB (2 * N)) n : Int) : ℂ) * x ^ n‖ ≤
        ∑' n : Nat, (Spec.qodd (n + 2 * N) : ℝ) * ‖x‖ ^ (n + 2 * N) := by
      have hzero_lt : ∀ n < 2 * N,
          (((Spec.qodd n : Int) - partFPS (oddLtB (2 * N)) n : Int) : ℂ) * x ^ n = 0 := by
        intro n hn
        rw [partFPS_oddLt_eq_qodd_of_lt hn, sub_self, Int.cast_zero, zero_mul]
      have hshift : (∑' n : Nat, (((Spec.qodd n : Int) - partFPS (oddLtB (2 * N)) n : Int) : ℂ) * x ^ n) =
          ∑' n : Nat, (((Spec.qodd (n + 2 * N) : Int) - partFPS (oddLtB (2 * N)) (n + 2 * N) : Int) : ℂ) *
            x ^ (n + 2 * N) := by
        have h1 := hnorm_sum.of_norm.sum_add_tsum_nat_add (2 * N)
        have h2 : ∑ n ∈ range (2 * N),
            (((Spec.qodd n : Int) - partFPS (oddLtB (2 * N)) n : Int) : ℂ) * x ^ n = 0 :=
          Finset.sum_eq_zero fun n hn => hzero_lt n (Finset.mem_range.mp hn)
        rw [h2, zero_add] at h1
        exact h1.symm
      rw [hshift]
      have htail_sum : Summable (fun n : Nat => (Spec.qodd (n + 2 * N) : ℝ) * ‖x‖ ^ (n + 2 * N)) :=
        hsum.comp_injective (fun a b h => by omega)
      calc ‖∑' n : Nat, (((Spec.qodd (n + 2 * N) : Int) - partFPS (oddLtB (2 * N)) (n + 2 * N) : Int) : ℂ) *
              x ^ (n + 2 * N)‖
          ≤ ∑' n : Nat, ‖(((Spec.qodd (n + 2 * N) : Int) - partFPS (oddLtB (2 * N)) (n + 2 * N) : Int) : ℂ) *
              x ^ (n + 2 * N)‖ := norm_tsum_le_tsum_norm (hnorm_sum.comp_injective (fun a b h => by omega))
        _ ≤ ∑' n : Nat, (Spec.qodd (n + 2 * N) : ℝ) * ‖x‖ ^ (n + 2 * N) := by
            refine Summable.tsum_le_tsum (fun n => ?_) (hnorm_sum.comp_injective (fun a b h => by omega)) htail_sum
            rw [norm_mul, Complex.norm_intCast, norm_pow]
            have hle1 := partFPS_oddLt_le_qodd N (n + 2 * N)
            have hge0 := partFPS_oddLt_nonneg N (n + 2 * N)
            have hcast : (((Spec.qodd (n + 2 * N) : Int) - partFPS (oddLtB (2 * N)) (n + 2 * N) : Int) : ℝ) =
                (Spec.qodd (n + 2 * N) : ℝ) - (partFPS (oddLtB (2 * N)) (n + 2 * N) : ℝ) := by push_cast; rfl
            rw [hcast]
            have habs : |(Spec.qodd (n + 2 * N) : ℝ) - (partFPS (oddLtB (2 * N)) (n + 2 * N) : ℝ)| ≤
                (Spec.qodd (n + 2 * N) : ℝ) := by
              have h1 : (0 : ℝ) ≤ (Spec.qodd (n + 2 * N) : ℝ) - (partFPS (oddLtB (2 * N)) (n + 2 * N) : ℝ) := by
                exact_mod_cast (show 0 ≤ (Spec.qodd (n + 2 * N) : Int) - partFPS (oddLtB (2 * N)) (n + 2 * N) by omega)
              have h2 : (0 : ℝ) ≤ (partFPS (oddLtB (2 * N)) (n + 2 * N) : ℝ) := by exact_mod_cast hge0
              rw [abs_of_nonneg h1]; linarith
            exact mul_le_mul_of_nonneg_right habs (pow_nonneg (norm_nonneg x) _)
    have hlt := hN0 N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg x) _))] at hlt
    exact lt_of_le_of_lt hle_tsum hlt
  -- Step 2: ∏_{m ∈ Ico N (2N)} (1 - x^{m+1}) → 1
  have htail_one : Tendsto (fun N : Nat => ∏ m ∈ Ico N (2 * N), (1 - x ^ (m + 1))) atTop (nhds 1) := by
    have hsum_zero : Tendsto (fun N : Nat => ∑ m ∈ Ico N (2 * N), ‖-(x ^ (m + 1))‖) atTop (nhds 0) := by
      refine squeeze_zero (g := fun N : Nat => ‖x‖ ^ N / (1 - ‖x‖))
        (fun N => Finset.sum_nonneg fun _ _ => norm_nonneg _) (fun N => ?_) ?_
      · calc ∑ m ∈ Ico N (2 * N), ‖-(x ^ (m + 1))‖
            = ∑ m ∈ Ico N (2 * N), ‖x‖ ^ (m + 1) := Finset.sum_congr rfl fun m _ => by rw [norm_neg, norm_pow]
          _ ≤ ∑ j ∈ range N, ‖x‖ ^ N * ‖x‖ ^ j := by
              have hshift : ∑ m ∈ Ico N (2 * N), ‖x‖ ^ (m + 1) = ∑ j ∈ range N, ‖x‖ ^ (N + j + 1) := by
                refine Finset.sum_bij (fun m _ => m - N) ?_ ?_ ?_ ?_
                · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
                · intro m1 hm1 m2 hm2 h; rw [Finset.mem_Ico] at hm1 hm2; omega
                · intro j hj; rw [Finset.mem_range] at hj; exact ⟨N + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro m hm; rw [Finset.mem_Ico] at hm; rw [Nat.add_sub_cancel' hm.1]
              rw [hshift]
              refine Finset.sum_le_sum fun j _ => ?_
              rw [← pow_add]
              exact pow_le_pow_of_le_one (norm_nonneg x) (le_of_lt hx) (by omega)
          _ = ‖x‖ ^ N * ∑ j ∈ range N, ‖x‖ ^ j := (Finset.mul_sum _ _ _).symm
          _ ≤ ‖x‖ ^ N * (1 / (1 - ‖x‖)) := by
              apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg x) N)
              rw [geom_sum_eq (ne_of_lt hx)]
              have hpos : 0 < 1 - ‖x‖ := by linarith
              have hne1 : ‖x‖ - 1 ≠ 0 := by linarith
              have hne2 : 1 - ‖x‖ ≠ 0 := ne_of_gt hpos
              rw [show (‖x‖ ^ N - 1) / (‖x‖ - 1) = (1 - ‖x‖ ^ N) / (1 - ‖x‖) by
                rw [div_eq_div_iff hne1 hne2]; ring]
              exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (norm_nonneg x) N]) (le_of_lt hpos)
          _ = ‖x‖ ^ N / (1 - ‖x‖) := by ring
      · have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg x) hx).div_const (1 - ‖x‖)
        rw [zero_div] at h1
        exact h1
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun N : Nat => Real.exp (∑ m ∈ Ico N (2 * N), ‖-(x ^ (m + 1))‖) - 1)
      (fun _ => norm_nonneg _) (fun N => ?_) ?_
    · have hrew : (∏ m ∈ Ico N (2 * N), (1 - x ^ (m + 1))) = ∏ m ∈ Ico N (2 * N), (1 + -(x ^ (m + 1))) :=
        Finset.prod_congr rfl fun _ _ => by ring
      rw [hrew]
      exact norm_prod_one_add_sub_one_le _ _
    · have h1 := ((Real.continuous_exp.tendsto 0).comp hsum_zero).sub_const 1
      simp only [Function.comp_def, Real.exp_zero, sub_self] at h1
      exact h1
  -- Step 3: Combine via euler_finite_telescope!
  have hprod_lim := hodd_lim.mul htail_one
  rw [mul_one] at hprod_lim
  refine hprod_lim.congr fun N => ?_
  have hne : ∀ j ∈ range N, (1 : ℂ) - x ^ (2 * j + 1) ≠ 0 := by
    intro j _ heq
    have h1 : x ^ (2 * j + 1) = 1 := (sub_eq_zero.mp heq).symm
    have hn : ‖x‖ ^ (2 * j + 1) = 1 := by rw [← norm_pow, h1, norm_one]
    have hlt : ‖x‖ ^ (2 * j + 1) < 1 := pow_lt_one₀ (norm_nonneg x) hx (by omega)
    linarith
  have hprod_ne : (∏ j ∈ range N, (1 - x ^ (2 * j + 1))) ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
  apply mul_right_cancel₀ hprod_ne
  rw [mul_comm (∏ j ∈ range N, (1 - x ^ (2 * j + 1))⁻¹), mul_assoc,
    ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun j hj => inv_mul_cancel₀ (hne j hj),
    mul_one, euler_finite_telescope N x]

/-- Logarithm of the Euler product: `logP z := ∑' m, Complex.log (1 + exp (-(m + 1) * z))`. -/
noncomputable def logP (z : ℂ) : ℂ :=
  ∑' m : Nat, Complex.log (1 + Complex.exp (-((m + 1 : Nat) : ℂ) * z))

/-- Elementary bound `‖Complex.log (1 + w)‖ ≤ 2 * ‖w‖` for `‖w‖ ≤ 1/2`. -/
lemma norm_clog_one_add_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + w)‖ ≤ 2 * ‖w‖ := by
  have hdiff : ∀ u ∈ Metric.closedBall (0 : ℂ) (1 / 2),
      DifferentiableAt ℂ (fun v => Complex.log (1 + v)) u := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have hslit : (1 + u) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      rw [Complex.add_re, Complex.one_re]
      have := Complex.abs_re_le_norm u
      linarith [(abs_le.mp (le_trans this hu)).1]
    exact ((differentiableAt_const (1 : ℂ)).add differentiableAt_id).clog hslit
  have hbound : ∀ u ∈ Metric.closedBall (0 : ℂ) (1 / 2),
      ‖deriv (fun v => Complex.log (1 + v)) u‖ ≤ 2 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have hslit : (1 + u) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      rw [Complex.add_re, Complex.one_re]
      have := Complex.abs_re_le_norm u
      linarith [(abs_le.mp (le_trans this hu)).1]
    have hd1 : HasDerivAt (fun v : ℂ => 1 + v) 1 u :=
      (hasDerivAt_id u).const_add (1 : ℂ)
    have hd := (hd1.clog hslit).deriv
    rw [hd, norm_div, norm_one]
    have hden : 1 / 2 ≤ ‖(1 : ℂ) + u‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-u)
      rw [sub_neg_eq_add, norm_one, norm_neg] at htri
      linarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by simp
  have hwmem : w ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound
    (convex_closedBall (0 : ℂ) (1 / 2)) h0 hwmem
  simpa [Complex.log_one] using hmvt

lemma summable_logP_term {z : ℂ} (hz : 0 < z.re) :
    Summable (fun m : Nat => Complex.log (1 + Complex.exp (-((m + 1 : Nat) : ℂ) * z))) := by
  have hlt : Real.exp (-z.re) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have htend : Tendsto (fun m : Nat => Real.exp (-z.re) ^ (m + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt (Real.exp_pos _)) hlt).comp
      (tendsto_add_atTop_nat 1)
  have hev : ∀ᶠ m : Nat in atTop, Real.exp (-z.re) ^ (m + 1) ≤ 1 / 2 :=
    (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h => le_of_lt h
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  rw [← summable_nat_add_iff M]
  refine Summable.of_norm_bounded (((summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _)) hlt).comp_injective
    (fun _ _ h => by dsimp only at h; omega : Function.Injective (fun m => m + M + 1))).mul_left 2) fun m => ?_
  have hnorm_e : ‖Complex.exp (-((m + M + 1 : Nat) : ℂ) * z)‖ = Real.exp (-z.re) ^ (m + M + 1) := by
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1
    have hre : (-((m + M + 1 : Nat) : ℂ) * z).re = -((m + M + 1 : Nat) : ℝ) * z.re := by
      rw [Complex.mul_re, Complex.neg_re, Complex.natCast_re, Complex.neg_im, Complex.natCast_im]
      ring
    rw [hre]; ring
  have hle : ‖Complex.exp (-((m + M + 1 : Nat) : ℂ) * z)‖ ≤ 1 / 2 := by
    rw [hnorm_e]; exact hM (m + M) (by omega)
  have hb := norm_clog_one_add_le hle
  rwa [hnorm_e] at hb

/-- Exponential of `logP z` equals `P_cplx (Complex.exp (-z))` for every `0 < z.re`. -/
theorem exp_logP_eq_P_cplx {z : ℂ} (hz : 0 < z.re) :
    Complex.exp (logP z) = P_cplx (Complex.exp (-z)) := by
  have hsum := summable_logP_term hz
  have hps := hsum.hasSum.tendsto_sum_nat
  have hexp_lim : Tendsto (fun N : Nat => Complex.exp (∑ m ∈ range N,
      Complex.log (1 + Complex.exp (-((m + 1 : Nat) : ℂ) * z)))) atTop (nhds (Complex.exp (logP z))) :=
    (Complex.continuous_exp.tendsto _).comp hps
  have hprod_eq : ∀ N : Nat,
      Complex.exp (∑ m ∈ range N, Complex.log (1 + Complex.exp (-((m + 1 : Nat) : ℂ) * z))) =
      ∏ m ∈ range N, (1 + Complex.exp (-z) ^ (m + 1)) := by
    intro N
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun m _ => ?_
    have hexp_pow : Complex.exp (-((m + 1 : Nat) : ℂ) * z) = Complex.exp (-z) ^ (m + 1) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hne : (1 : ℂ) + Complex.exp (-((m + 1 : Nat) : ℂ) * z) ≠ 0 := by
      intro h
      have h1 : Complex.exp (-((m + 1 : Nat) : ℂ) * z) = -1 := eq_neg_of_add_eq_zero_right h
      have hnorm := congrArg norm h1
      rw [hexp_pow, norm_pow, norm_neg, norm_one] at hnorm
      have hlt : ‖Complex.exp (-z)‖ ^ (m + 1) < 1 :=
        pow_lt_one₀ (norm_nonneg _) (norm_exp_neg_lt_one hz) (by omega)
      linarith
    rw [Complex.exp_log hne, hexp_pow]
  have hprod_lim : Tendsto (fun N : Nat => ∏ m ∈ range N, (1 + Complex.exp (-z) ^ (m + 1))) atTop
      (nhds (Complex.exp (logP z))) :=
    hexp_lim.congr hprod_eq
  exact tendsto_nhds_unique hprod_lim (tendsto_euler_prod_P_cplx (norm_exp_neg_lt_one hz))

/-! ## Section 2: Fourier coefficient extraction on `[-π, π]` -/

private lemma norm_exp_neg_add_I_lt_one {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    ‖Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))‖ < 1 := by
  have hrew : -(t : ℂ) + Complex.I * (θ : ℂ) = -((t : ℂ) - Complex.I * (θ : ℂ)) := by ring
  rw [hrew]
  exact norm_exp_neg_lt_one (by simp [ht])

private lemma integral_exp_I_int_mul (m : Int) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast; ring
  · simp only [hm, ↓reduceIte]
    have hne : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hm)
    let F : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) / (Complex.I * (m : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * (m : ℂ) * (t : ℂ)) (Complex.I * (m : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (m : ℂ))
      have h2 := (h1.cexp).div_const (Complex.I * (m : ℂ))
      have h3 : Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) * (Complex.I * (m : ℂ)) / (Complex.I * (m : ℂ)) =
          Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := mul_div_cancel_right₀ _ hne
      rwa [h3] at h2
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) volume
        (-Real.pi) Real.pi := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    unfold F
    have hper : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have hdiff : Complex.I * (m : ℂ) * (Real.pi : ℂ) =
          Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

/-- General Fourier coefficient extraction: if `∑ c_m x^m = F x` with `∑ ‖c_m‖ e^{-m t} < ∞` (`t > 0`),
then `c_n = (2π)⁻¹ ∫_{-π}^{π} F(e^{-t + iθ}) e^{n(t - iθ)} dθ`. -/
theorem fourier_extract_hasSum {c : Nat → ℂ} {F : ℂ → ℂ} {t : ℝ} (_ht : 0 < t)
    (hnorm : Summable (fun m : Nat => ‖c m‖ * Real.exp (-(m : ℝ) * t)))
    (hsum : ∀ θ : ℝ, HasSum (fun m : Nat => c m * Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)) ^ m)
      (F (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))))) (n : Nat) :
    c n = ((2 * Real.pi : ℂ))⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi,
        F (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
          Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ))) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hpi]
  let g : Nat → ℝ → ℂ := fun m θ =>
    c m * Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)) ^ m *
      Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ)))
  have hfg : ∀ θ : ℝ,
      F (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
        Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ))) = ∑' m : Nat, g m θ := by
    intro θ
    exact ((hsum θ).mul_right _).tsum_eq.symm
  simp_rw [hfg]
  have hg_norm_eq : ∀ m (θ : ℝ), ‖g m θ‖ = ‖c m‖ * Real.exp (-(m : ℝ) * t) * Real.exp ((n : ℝ) * t) := by
    intro m θ
    unfold g
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp, Complex.norm_exp]
    have h1 : (-(t : ℂ) + Complex.I * (θ : ℂ)).re = -t := by simp
    have h2 : ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ))).re = (n : ℝ) * t := by
      rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im]
      simp
    rw [h1, h2, ← Real.exp_nat_mul]
    rw [show (m : ℝ) * -t = -(m : ℝ) * t by ring]
  have hg_int : ∀ m : Nat, Integrable (g m) (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    intro m
    have hcont : Continuous (g m) := by unfold g; fun_prop
    exact hcont.integrableOn_Ioc
  have hg_sum_int : Summable (fun m : Nat => ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖g m θ‖) := by
    have hvol : (volume (Set.Ioc (-Real.pi) Real.pi)).toReal = 2 * Real.pi := by
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring
    have heq : (fun m : Nat => ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖g m θ‖) =
        fun m => (2 * Real.pi * Real.exp ((n : ℝ) * t)) * (‖c m‖ * Real.exp (-(m : ℝ) * t)) := by
      funext m
      simp_rw [hg_norm_eq m]
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol]
      ring
    rw [heq]
    exact hnorm.mul_left _
  rw [← integral_tsum_of_summable_integral_norm hg_int hg_sum_int]
  have hterm_int : ∀ m : Nat, ∫ θ in Set.Ioc (-Real.pi) Real.pi, g m θ =
      if m = n then c n * (2 * Real.pi : ℂ) else 0 := by
    intro m
    rw [← intervalIntegral.integral_of_le hpi]
    have hrew : ∀ θ : ℝ, g m θ =
        (c m * Complex.exp (((n : ℂ) - (m : ℂ)) * (t : ℂ))) *
          Complex.exp (Complex.I * (((m : Int) - (n : Int) : Int) : ℂ) * (θ : ℂ)) := by
      intro θ
      unfold g
      rw [← Complex.exp_nat_mul, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hrew, intervalIntegral.integral_const_mul, integral_exp_I_int_mul]
    by_cases hmn : m = n
    · subst hmn
      simp
    · have hne : (m : Int) - (n : Int) ≠ 0 := by omega
      simp [hmn, hne]
  simp_rw [hterm_int]
  rw [tsum_ite_eq]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  field_simp

/-- Cauchy integral for `q(n)`. -/
theorem qodd_eq_integral {t : ℝ} (ht : 0 < t) (n : Nat) :
    (Spec.qodd n : ℂ) = ((2 * Real.pi : ℂ))⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi,
        P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
          Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ))) := by
  have hnorm : Summable (fun m : Nat => ‖(Spec.qodd m : ℂ)‖ * Real.exp (-(m : ℝ) * t)) := by
    have h := summable_qodd_norm (x := Complex.exp (-(t : ℂ))) (norm_exp_neg_lt_one (by simpa using ht))
    refine h.congr fun m => ?_
    rw [Complex.norm_natCast, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, ← Real.exp_nat_mul]
    congr 2; ring
  exact fourier_extract_hasSum ht hnorm (fun θ => hasSum_P_cplx (norm_exp_neg_add_I_lt_one ht θ)) n

/-- Generating function of `Qsum n = ∑_{m ≤ n} q(m)` is `P_cplx x / (1 - x)`. -/
lemma hasSum_Qsum_cplx {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun n : Nat => ‖(Spec.Qsum n : ℂ) * x ^ n‖) ∧
    HasSum (fun n : Nat => (Spec.Qsum n : ℂ) * x ^ n) (P_cplx x / (1 - x)) := by
  have h1 : Summable (fun n : Nat => ‖(Spec.qodd n : ℂ) * x ^ n‖) :=
    (summable_qodd_norm hx).congr fun n => by rw [norm_mul, Complex.norm_natCast, norm_pow]
  have h2 : Summable (fun n : Nat => ‖x ^ n‖) :=
    (summable_geometric_of_lt_one (norm_nonneg x) hx).congr fun n => (norm_pow x n).symm
  have hcauchy_n := summable_norm_sum_mul_range_of_summable_norm h1 h2
  have hcauchy := hasSum_sum_range_mul_of_summable_norm h1 h2
  rw [(hasSum_P_cplx hx).tsum_eq, (hasSum_geometric_of_norm_lt_one hx).tsum_eq, ← div_eq_mul_inv] at hcauchy
  have hterm : ∀ n : Nat, ∑ k ∈ range (n + 1), ((Spec.qodd k : ℂ) * x ^ k) * x ^ (n - k) =
      (Spec.Qsum n : ℂ) * x ^ n := by
    intro n
    unfold Spec.Qsum
    rw [← sum_range_eq_list_sum]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
  exact ⟨hcauchy_n.congr fun n => by rw [hterm n], hcauchy.congr_fun fun n => (hterm n).symm⟩

/-- Cauchy integral for `Q_1(n)`. -/
theorem Qsum_eq_integral {t : ℝ} (ht : 0 < t) (n : Nat) :
    (Spec.Qsum n : ℂ) = ((2 * Real.pi : ℂ))⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi,
        (P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) /
          (1 - Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)))) *
          Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ))) := by
  have hnorm : Summable (fun m : Nat => ‖(Spec.Qsum m : ℂ)‖ * Real.exp (-(m : ℝ) * t)) := by
    have h := (hasSum_Qsum_cplx (x := Complex.exp (-(t : ℂ))) (norm_exp_neg_lt_one (by simpa using ht))).1
    refine h.congr fun m => ?_
    rw [norm_mul, norm_pow, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, ← Real.exp_nat_mul]
    congr 2; ring
  exact fourier_extract_hasSum (F := fun x => P_cplx x / (1 - x)) ht hnorm
    (fun θ => (hasSum_Qsum_cplx (norm_exp_neg_add_I_lt_one ht θ)).2) n

/-- Cauchy integral for `q(n) - q(n - 1)` (`1 ≤ n`). -/
theorem qdiff_eq_integral {t : ℝ} (ht : 0 < t) {n : Nat} (hn : 1 ≤ n) :
    ((Spec.qodd n : ℂ) - (Spec.qodd (n - 1) : ℂ)) = ((2 * Real.pi : ℂ))⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi,
        (P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
          (1 - Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)))) *
          Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ))) := by
  have h1 := qodd_eq_integral ht n
  have h2 := qodd_eq_integral ht (n - 1)
  have hint1 : IntervalIntegrable (fun θ : ℝ =>
      P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
        Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ)))) volume (-Real.pi) Real.pi := by
    have hcont : Continuous (fun θ : ℝ =>
        P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)))) := by
      have hsc := summable_qodd_norm (x := Complex.exp (-(t : ℂ))) (norm_exp_neg_lt_one (by simpa using ht))
      apply continuous_tsum (fun m => by fun_prop) hsc (fun m θ => ?_)
      rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_exp, Complex.norm_exp]
      simp
    exact (hcont.mul (by fun_prop)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ : ℝ =>
      P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
        Complex.exp (((n - 1 : Nat) : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ)))) volume (-Real.pi) Real.pi := by
    have hcont : Continuous (fun θ : ℝ =>
        P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)))) := by
      have hsc := summable_qodd_norm (x := Complex.exp (-(t : ℂ))) (norm_exp_neg_lt_one (by simpa using ht))
      apply continuous_tsum (fun m => by fun_prop) hsc (fun m θ => ?_)
      rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_exp, Complex.norm_exp]
      simp
    exact (hcont.mul (by fun_prop)).intervalIntegrable _ _
  rw [h1, h2, ← mul_sub, ← intervalIntegral.integral_sub hint1 hint2]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hexp : Complex.exp (((n - 1 : Nat) : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ))) =
      Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)) *
        Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    rw [Nat.cast_sub hn, Nat.cast_one]
    ring
  rw [hexp]; ring

/-- Continuity of `θ ↦ P_cplx (exp (-t + I * θ))` for `t > 0`. -/
lemma continuous_P_cplx_circle {t : ℝ} (ht : 0 < t) :
    Continuous (fun θ : ℝ => P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)))) := by
  have hsc := summable_qodd_norm (x := Complex.exp (-(t : ℂ))) (norm_exp_neg_lt_one (by simpa using ht))
  apply continuous_tsum (fun m => by fun_prop) hsc (fun m θ => ?_)
  rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_exp, Complex.norm_exp]
  simp

/-- Absolute summability of `∑ ‖(Spec.ratio H n : ℂ) * x^n‖` on `‖x‖ < 1` (needed for Cauchy product). -/
lemma summable_ratio_norm (H : Nat) {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun n : Nat => ‖(Spec.ratio H n : ℂ) * x ^ n‖) := by
  have hterm : ∀ a ∈ range H, ∀ r ∈ range (a / 2 + 1),
      Summable (fun n : Nat => ‖(Spec.divX (2 * (H - 1 - a + 1 + r)) (Spec.ratioNum H a r) n : ℂ) * x ^ n‖) := by
    intro a _ r _
    set E := H - 1 - a + 1 + r
    set D := 2 * (a / 2) + r * (r - 1) + (if a % 2 = 0 then 1 else 3) * E +
      2 * ((H - 1 - a) * (a / 2) + r * (a / 2 - r))
    have hD : ∀ n, D < n → Spec.ratioNum H a r n = 0 := fun n hn => ratioNum_eq_zero_of_gt H a r n hn
    set C : ℝ := ∑ m ∈ range (D + 1), |(Spec.ratioNum H a r m : ℝ)|
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left C)
    rw [norm_mul, Complex.norm_intCast, norm_pow]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg x) n)
    unfold Spec.divX
    rw [← sum_range_eq_list_sum]
    push_cast
    set S := (range (n / (2 * E) + 1)).filter (fun j => n - j * (2 * E) ≤ D)
    have hinj : Set.InjOn (fun j => n - j * (2 * E)) (S : Set Nat) := by
      intro j1 hj1 j2 hj2 heq
      dsimp only at heq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at hj1 hj2
      have h1 : j1 * (2 * E) ≤ n := le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.div_mul_le_self n (2 * E))
      have h2 : j2 * (2 * E) ≤ n := le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.div_mul_le_self n (2 * E))
      have hmul : j1 * (2 * E) = j2 * (2 * E) := by omega
      exact Nat.eq_of_mul_eq_mul_right (by unfold E; omega) hmul
    have hsub : S.image (fun j => n - j * (2 * E)) ⊆ range (D + 1) := by
      intro m hm
      rw [Finset.mem_image] at hm
      rcases hm with ⟨j, hj, rfl⟩
      simp only [S, Finset.mem_filter] at hj
      exact Finset.mem_range.mpr (by omega)
    calc |∑ j ∈ range (n / (2 * E) + 1), (Spec.ratioNum H a r (n - j * (2 * E)) : ℝ)|
        ≤ ∑ j ∈ range (n / (2 * E) + 1), |(Spec.ratioNum H a r (n - j * (2 * E)) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ S, |(Spec.ratioNum H a r (n - j * (2 * E)) : ℝ)| := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with h
          · rfl
          · rw [hD _ (by omega), Int.cast_zero, abs_zero]
      _ = ∑ m ∈ S.image (fun j => n - j * (2 * E)), |(Spec.ratioNum H a r m : ℝ)| :=
          (Finset.sum_image (f := fun m => |(Spec.ratioNum H a r m : ℝ)|) hinj).symm
      _ ≤ ∑ m ∈ range (D + 1), |(Spec.ratioNum H a r m : ℝ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
  have hsum_all : Summable (fun n : Nat => ∑ a ∈ range H, ∑ r ∈ range (a / 2 + 1),
      ‖(Spec.divX (2 * (H - 1 - a + 1 + r)) (Spec.ratioNum H a r) n : ℂ) * x ^ n‖) :=
    summable_sum fun a ha => summable_sum (hterm a ha)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_all
  unfold Spec.ratio
  rw [← sum_range_eq_list_sum]
  have hinner : ∀ a, ((List.range (a / 2 + 1)).map (fun r =>
      Spec.divX (2 * (H - 1 - a + 1 + r)) (Spec.ratioNum H a r) n)).sum =
      ∑ r ∈ range (a / 2 + 1), Spec.divX (2 * (H - 1 - a + 1 + r)) (Spec.ratioNum H a r) n :=
    fun a => (sum_range_eq_list_sum _ _).symm
  simp_rw [hinner]
  push_cast
  rw [Finset.sum_mul]
  calc ‖∑ a ∈ range H, (∑ r ∈ range (a / 2 + 1),
          (Spec.divX (2 * (H - 1 - a + 1 + r)) (Spec.ratioNum H a r) n : ℂ)) * x ^ n‖
      ≤ ∑ a ∈ range H, ‖(∑ r ∈ range (a / 2 + 1),
          (Spec.divX (2 * (H - 1 - a + 1 + r)) (Spec.ratioNum H a r) n : ℂ)) * x ^ n‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ range H, ∑ r ∈ range (a / 2 + 1),
          ‖(Spec.divX (2 * (H - 1 - a + 1 + r)) (Spec.ratioNum H a r) n : ℂ) * x ^ n‖ := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.sum_mul]
        exact norm_sum_le _ _

/-- Cauchy integral for `conv qodd (ratio H) n`, which equals `b H n` for `1 ≤ H`. -/
theorem conv_qodd_ratio_eq_integral (H : Nat) {t : ℝ} (ht : 0 < t) (n : Nat) :
    (Spec.conv (fun m => (Spec.qodd m : Int)) (Spec.ratio H) n : ℂ) = ((2 * Real.pi : ℂ))⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi,
        (P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
          RH_cplx H (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)))) *
          Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ))) := by
  have hcauchy : ∀ {x : ℂ}, ‖x‖ < 1 →
      Summable (fun m : Nat => ‖(Spec.conv (fun i => (Spec.qodd i : Int)) (Spec.ratio H) m : ℂ) * x ^ m‖) ∧
      HasSum (fun m : Nat => (Spec.conv (fun i => (Spec.qodd i : Int)) (Spec.ratio H) m : ℂ) * x ^ m)
        (P_cplx x * RH_cplx H x) := by
    intro x hx
    have hq : Summable (fun i : Nat => ‖(Spec.qodd i : ℂ) * x ^ i‖) :=
      (summable_qodd_norm hx).congr fun i => by rw [norm_mul, Complex.norm_natCast, norm_pow]
    have hr := summable_ratio_norm H hx
    have hcn := summable_norm_sum_mul_range_of_summable_norm hq hr
    have hc := hasSum_sum_range_mul_of_summable_norm hq hr
    rw [(hasSum_P_cplx hx).tsum_eq, (hasSum_ratio_cplx H hx).tsum_eq] at hc
    have hterm : ∀ m : Nat, ∑ i ∈ range (m + 1), ((Spec.qodd i : ℂ) * x ^ i) *
        ((Spec.ratio H (m - i) : ℂ) * x ^ (m - i)) =
        (Spec.conv (fun i => (Spec.qodd i : Int)) (Spec.ratio H) m : ℂ) * x ^ m := by
      intro m
      unfold Spec.conv
      rw [← sum_range_eq_list_sum]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hpow : x ^ i * x ^ (m - i) = x ^ m := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      calc ((Spec.qodd i : ℂ) * x ^ i) * ((Spec.ratio H (m - i) : ℂ) * x ^ (m - i))
          = (Spec.qodd i : ℂ) * (Spec.ratio H (m - i) : ℂ) * (x ^ i * x ^ (m - i)) := by ring
        _ = (Spec.qodd i : ℂ) * (Spec.ratio H (m - i) : ℂ) * x ^ m := by rw [hpow]
    exact ⟨hcn.congr fun m => by rw [hterm m], hc.congr_fun fun m => (hterm m).symm⟩
  have hnorm : Summable (fun m : Nat =>
      ‖(Spec.conv (fun i => (Spec.qodd i : Int)) (Spec.ratio H) m : ℂ)‖ * Real.exp (-(m : ℝ) * t)) := by
    have h := (hcauchy (x := Complex.exp (-(t : ℂ))) (norm_exp_neg_lt_one (by simpa using ht))).1
    refine h.congr fun m => ?_
    rw [norm_mul, norm_pow, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, ← Real.exp_nat_mul]
    congr 2; ring
  exact fourier_extract_hasSum (F := fun x => P_cplx x * RH_cplx H x) ht hnorm
    (fun θ => (hcauchy (norm_exp_neg_add_I_lt_one ht θ)).2) n

/-- Continuity of `θ ↦ RH_cplx H (exp (-t + I * θ))` for `t > 0`. -/
lemma continuous_RH_cplx_circle (H : Nat) {t : ℝ} (ht : 0 < t) :
    Continuous (fun θ : ℝ => RH_cplx H (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)))) := by
  unfold RH_cplx
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun r _ => ?_
  have hne : ∀ θ : ℝ, (1 : ℂ) - Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)) ^ (2 * (H - 1 - a + 1 + r)) ≠ 0 := by
    intro θ heq
    have h1 : Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)) ^ (2 * (H - 1 - a + 1 + r)) = 1 :=
      (sub_eq_zero.mp heq).symm
    have hnorm := congrArg norm h1
    rw [norm_pow, Complex.norm_exp, norm_one] at hnorm
    have hre : (-(t : ℂ) + Complex.I * (θ : ℂ)).re = -t := by simp
    rw [hre] at hnorm
    have hlt : Real.exp (-t) ^ (2 * (H - 1 - a + 1 + r)) < 1 :=
      pow_lt_one₀ (le_of_lt (Real.exp_pos _)) (Real.exp_lt_one_iff.mpr (by linarith)) (by omega)
    linarith
  have hbox_cont : ∀ h d : Nat, Continuous (fun q : ℂ => boxPoly h d (q ^ 2)) := by
    intro h d; unfold boxPoly; fun_prop
  have hq_cont : Continuous (fun θ : ℝ => Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) := by fun_prop
  refine Continuous.div ?_ ?_ hne
  · exact (((continuous_const.mul (hq_cont.pow _)).mul ((hbox_cont _ _).comp hq_cont)).mul
      ((hbox_cont _ _).comp hq_cont))
  · exact continuous_const.sub (hq_cont.pow _)

/-- Continuity of `θ ↦ deltaK k (exp (-t + I * θ))` for `t > 0`. -/
lemma continuous_deltaK_circle (k : Nat) {t : ℝ} (ht : 0 < t) :
    Continuous (fun θ : ℝ => deltaK k (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)))) := by
  unfold deltaK
  have hne : ∀ θ : ℝ, (1 : ℂ) - Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)) ≠ 0 := by
    intro θ heq
    have h1 : Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)) = 1 := (sub_eq_zero.mp heq).symm
    have hnorm := congrArg norm h1
    rw [Complex.norm_exp, norm_one] at hnorm
    have hre : (-(t : ℂ) + Complex.I * (θ : ℂ)).re = -t := by simp
    rw [hre] at hnorm
    linarith [Real.exp_lt_one_iff.mpr (show -t < 0 by linarith)]
  have hq : Continuous (fun θ : ℝ => Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) := by fun_prop
  exact ((continuous_RH_cplx_circle k ht).sub (continuous_RH_cplx_circle (k + 1) ht)).sub
    (((continuous_const.div (continuous_const.sub hq) hne).add continuous_const).add
      (continuous_const.mul (continuous_const.sub hq)))

/-- Cauchy integral for the coefficient of `x^n` in `P_cplx x * deltaK k x`, where `deltaK k` uses the
odd-index terms `DaC k`, `DeC k`, `DfC k` at every `k`. For odd `k ≥ 3` this coefficient is the
Laurent remainder `Err_k(n)`. -/
theorem errK_eq_integral (k n : Nat) (_hk : 1 ≤ k) (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (hbk : (Spec.b k n : Int) = Spec.conv (fun m => (Spec.qodd m : Int)) (Spec.ratio k) n)
    (hbk1 : (Spec.b (k + 1) n : Int) = Spec.conv (fun m => (Spec.qodd m : Int)) (Spec.ratio (k + 1)) n) :
    (((Spec.b k n : ℂ) - (Spec.b (k + 1) n : ℂ)) -
      (DaC k * (Spec.Qsum n : ℂ) + DeC k * (Spec.qodd n : ℂ) +
        DfC k * ((Spec.qodd n : ℂ) - (Spec.qodd (n - 1) : ℂ)))) =
    ((2 * Real.pi : ℂ))⁻¹ *
      ∫ θ in (-Real.pi)..Real.pi,
        (P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
          deltaK k (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)))) *
          Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ))) := by
  have hbkC : (Spec.b k n : ℂ) = (Spec.conv (fun m => (Spec.qodd m : Int)) (Spec.ratio k) n : ℂ) := by
    exact_mod_cast hbk
  have hbk1C : (Spec.b (k + 1) n : ℂ) = (Spec.conv (fun m => (Spec.qodd m : Int)) (Spec.ratio (k + 1)) n : ℂ) := by
    exact_mod_cast hbk1
  rw [hbkC, hbk1C, conv_qodd_ratio_eq_integral k ht n, conv_qodd_ratio_eq_integral (k + 1) ht n,
    Qsum_eq_integral ht n, qdiff_eq_integral ht hn, qodd_eq_integral ht n]
  have hP := continuous_P_cplx_circle ht
  have hE : Continuous (fun θ : ℝ => Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ)))) := by fun_prop
  have hq : Continuous (fun θ : ℝ => Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) := by fun_prop
  have hne : ∀ θ : ℝ, (1 : ℂ) - Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)) ≠ 0 := by
    intro θ heq
    have h1 : Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)) = 1 := (sub_eq_zero.mp heq).symm
    have hnorm := congrArg norm h1
    rw [Complex.norm_exp, norm_one] at hnorm
    have hre : (-(t : ℂ) + Complex.I * (θ : ℂ)).re = -t := by simp
    rw [hre] at hnorm
    linarith [Real.exp_lt_one_iff.mpr (show -t < 0 by linarith)]
  have hi1 : IntervalIntegrable (fun θ => P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
      RH_cplx k (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
      Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ)))) volume (-Real.pi) Real.pi :=
    ((hP.mul (continuous_RH_cplx_circle k ht)).mul hE).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
      RH_cplx (k + 1) (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
      Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ)))) volume (-Real.pi) Real.pi :=
    ((hP.mul (continuous_RH_cplx_circle (k + 1) ht)).mul hE).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ => DaC k *
      (P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) /
        (1 - Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
        Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ))))) volume (-Real.pi) Real.pi :=
    (continuous_const.mul ((hP.div (continuous_const.sub hq) hne).mul hE)).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun θ => DeC k *
      (P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
        Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ))))) volume (-Real.pi) Real.pi :=
    (continuous_const.mul (hP.mul hE)).intervalIntegrable _ _
  have hi5 : IntervalIntegrable (fun θ => DfC k *
      (P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
        (1 - Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))) *
        Complex.exp ((n : ℂ) * ((t : ℂ) - Complex.I * (θ : ℂ))))) volume (-Real.pi) Real.pi :=
    (continuous_const.mul ((hP.mul (continuous_const.sub hq)).mul hE)).intervalIntegrable _ _
  -- Factor out (2π)⁻¹ and combine all 5 integrals
  have hpull : ∀ (c I : ℂ), c * (((2 * Real.pi : ℂ))⁻¹ * I) = ((2 * Real.pi : ℂ))⁻¹ * (c * I) := by
    intro c I; ring
  rw [hpull, hpull, hpull, ← intervalIntegral.integral_const_mul (DaC k),
    ← intervalIntegral.integral_const_mul (DeC k), ← intervalIntegral.integral_const_mul (DfC k),
    ← mul_sub, ← mul_add, ← mul_add, ← mul_sub,
    ← intervalIntegral.integral_sub hi1 hi2,
    ← intervalIntegral.integral_add hi3 hi4,
    ← intervalIntegral.integral_add (hi3.add hi4) hi5,
    ← intervalIntegral.integral_sub (hi1.sub hi2) ((hi3.add hi4).add hi5)]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  unfold deltaK
  ring

/-! ## Section 3: First-order Euler–Maclaurin bound on `logP z` -/

/-- Uniform sector lower bound: if `0 ≤ w.re` and `|w.im| ≤ w.re`, then `1/2 ≤ (1 + exp (-w)).re`. -/
lemma one_add_exp_neg_re_ge_half {w : ℂ} (_hre : 0 ≤ w.re) (him : |w.im| ≤ w.re) :
    (1 / 2 : ℝ) ≤ (1 + Complex.exp (-w)).re := by
  rw [Complex.add_re, Complex.one_re, Complex.exp_re, Complex.neg_re, Complex.neg_im, Real.cos_neg]
  by_cases h1 : w.re ≤ 1
  · have hcos : 0 ≤ Real.cos w.im := by
      apply Real.cos_nonneg_of_mem_Icc
      have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
      constructor <;> linarith [(abs_le.mp him).1, (abs_le.mp him).2]
    have hexp : 0 ≤ Real.exp (-w.re) := le_of_lt (Real.exp_pos _)
    nlinarith
  · push Not at h1
    have hexp : Real.exp (-w.re) ≤ 1 / 2 := by
      have he1 : Real.exp 1 ≥ 2 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hew : Real.exp 1 ≤ Real.exp w.re := Real.exp_le_exp.mpr (le_of_lt h1)
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (le_trans he1 hew)
    have hcos : -1 ≤ Real.cos w.im := Real.neg_one_le_cos w.im
    have hexp0 : 0 ≤ Real.exp (-w.re) := le_of_lt (Real.exp_pos _)
    nlinarith

lemma one_add_exp_neg_mem_slitPlane {w : ℂ} (hre : 0 ≤ w.re) (him : |w.im| ≤ w.re) :
    (1 + Complex.exp (-w)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  linarith [one_add_exp_neg_re_ge_half hre him]

/-- Mercator power series `Complex.log (1 + w) = ∑' j, (-1)^j * w^(j+1) / (j + 1)` on `‖w‖ < 1`. -/
lemma hasSum_clog_one_add {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun j : Nat => (-1 : ℂ) ^ j * w ^ (j + 1) / ((j + 1 : Nat) : ℂ)) (Complex.log (1 + w)) := by
  have hslit : ∀ s ∈ Set.uIcc (0 : ℝ) 1, (1 + (s : ℂ) * w) ∈ Complex.slitPlane := by
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    rw [Complex.mem_slitPlane_iff]
    left
    rw [Complex.add_re, Complex.one_re]
    have hsw : ‖(s : ℂ) * w‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      nlinarith [norm_nonneg w, hs.2]
    have := Complex.abs_re_le_norm ((s : ℂ) * w)
    linarith [(abs_lt.mp (lt_of_le_of_lt this hsw)).1]
  -- FTC: ∫_0^1 w / (1 + s w) ds = log (1 + w)
  have hftc : ∫ s in (0 : ℝ)..1, w / (1 + (s : ℂ) * w) = Complex.log (1 + w) := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.log (1 + (t : ℂ) * w)) (w / (1 + (s : ℂ) * w)) s := by
      intro s hs
      have h1 : HasDerivAt (fun t : ℝ => (1 : ℂ) + (t : ℂ) * w) w s := by
        have h0 := (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w
        have h0' : HasDerivAt (fun t : ℝ => (t : ℂ) * w) w s := by simpa using h0
        simpa using h0'.const_add (1 : ℂ)
      exact h1.clog_real (hslit s hs)
    have hcont : ContinuousOn (fun s : ℝ => w / (1 + (s : ℂ) * w)) (Set.uIcc 0 1) := by
      refine ContinuousOn.div continuousOn_const (by fun_prop) fun s hs => ?_
      exact Complex.slitPlane_ne_zero (hslit s hs)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp [Complex.log_one]
  -- Expand w / (1 + s w) = ∑' j, (-1)^j * s^j * w^(j+1) and swap integral and tsum
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hftc
  let g : Nat → ℝ → ℂ := fun j s => (-1 : ℂ) ^ j * (s : ℂ) ^ j * w ^ (j + 1)
  have hpoint : ∀ s ∈ Set.Ioc (0 : ℝ) 1, w / (1 + (s : ℂ) * w) = ∑' j : Nat, g j s := by
    intro s hs
    have hlt : ‖-((s : ℂ) * w)‖ < 1 := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs.1)]
      nlinarith [norm_nonneg w, hs.2]
    have hgeo := (hasSum_geometric_of_norm_lt_one hlt).mul_left w
    rw [sub_neg_eq_add, ← div_eq_mul_inv] at hgeo
    rw [← hgeo.tsum_eq]
    congr 1; funext j
    unfold g
    rw [neg_pow, mul_pow, pow_succ]
    ring
  have hg_int : ∀ j : Nat, Integrable (g j) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro j; exact (show Continuous (g j) by unfold g; fun_prop).integrableOn_Ioc
  have hg_sum : Summable (fun j : Nat => ∫ s in Set.Ioc (0 : ℝ) 1, ‖g j s‖) := by
    have hbound : ∀ j : Nat, ∫ s in Set.Ioc (0 : ℝ) 1, ‖g j s‖ ≤ ‖w‖ ^ (j + 1) := by
      intro j
      have hle : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖g j s‖ ≤ ‖w‖ ^ (j + 1) := by
        intro s hs
        unfold g
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
          norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs.1)]
        have hsj : s ^ j ≤ 1 := pow_le_one₀ (le_of_lt hs.1) hs.2
        nlinarith [pow_nonneg (norm_nonneg w) (j + 1)]
      calc ∫ s in Set.Ioc (0 : ℝ) 1, ‖g j s‖
          ≤ ∫ _s in Set.Ioc (0 : ℝ) 1, ‖w‖ ^ (j + 1) :=
            setIntegral_mono_on (hg_int j).norm
              (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
              measurableSet_Ioc hle
        _ = ‖w‖ ^ (j + 1) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by norm_num)]
            ring
    refine Summable.of_nonneg_of_le (fun j => setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _)
      hbound ((summable_geometric_of_lt_one (norm_nonneg w) hw).comp_injective
        (fun _ _ h => by dsimp only at h; omega : Function.Injective (fun j => j + 1)))
  have hhas := hasSum_integral_of_summable_integral_norm hg_int hg_sum
  have hcongr : ∫ s in Set.Ioc (0 : ℝ) 1, (∑' j : Nat, g j s) = Complex.log (1 + w) := by
    rw [← hftc]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => (hpoint s hs).symm
  rw [hcongr] at hhas
  refine hhas.congr_fun fun j => ?_
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hrew : ∀ s : ℝ, g j s = ((-1 : ℂ) ^ j * w ^ (j + 1)) * (s : ℂ) ^ j := by intro s; unfold g; ring
  simp_rw [hrew, intervalIntegral.integral_const_mul]
  have hint_pow : ∫ s in (0 : ℝ)..1, (s : ℂ) ^ j = 1 / ((j + 1 : Nat) : ℂ) := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ) ^ (j + 1) / ((j + 1 : Nat) : ℂ)) ((s : ℂ) ^ j) s := by
      intro s _
      have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := by simpa using (hasDerivAt_id s).ofReal_comp
      have h1 := (hof.fun_pow (j + 1)).div_const ((j + 1 : Nat) : ℂ)
      have hne : ((j + 1 : Nat) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      have heq : ((j + 1 : Nat) : ℂ) * (s : ℂ) ^ (j + 1 - 1) * 1 / ((j + 1 : Nat) : ℂ) = (s : ℂ) ^ j := by
        simp only [Nat.add_sub_cancel, mul_one]; field_simp
      rwa [heq] at h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous fun s : ℝ => (s : ℂ) ^ j).intervalIntegrable 0 1)]
    simp
  rw [hint_pow]; ring

/-- Alternating zeta(2) value: `∑' j : Nat, (-1)^j / (j + 1)^2 = π^2 / 12`. -/
lemma hasSum_alt_zeta_two :
    HasSum (fun j : Nat => (-1 : ℂ) ^ j / ((j + 1 : Nat) : ℂ) ^ 2) ((Real.pi : ℂ) ^ 2 / 12) := by
  have hz2R := hasSum_zeta_two
  have hpos : HasSum (fun j : Nat => (1 : ℝ) / ((j + 1 : Nat) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1 (f := fun n : Nat => (1 : ℝ) / (n : ℝ) ^ 2)).mpr hz2R
    simpa using h
  have hposC : HasSum (fun j : Nat => (1 : ℂ) / ((j + 1 : Nat) : ℂ) ^ 2) ((Real.pi : ℂ) ^ 2 / 6) := by
    have h := Complex.ofRealCLM.hasSum hpos
    convert h using 1
    · funext j; simp only [Complex.ofRealCLM_apply]; push_cast; rfl
    · simp only [Complex.ofRealCLM_apply]; push_cast; rfl
  have heven : HasSum (fun m : Nat => (1 : ℂ) / ((2 * (m + 1) : Nat) : ℂ) ^ 2) ((Real.pi : ℂ) ^ 2 / 24) := by
    have h := hposC.mul_left ((1 / 4 : ℂ))
    convert h using 1
    · funext m
      push_cast
      have hne : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      field_simp; ring
    · ring
  -- Compute ∑_{j ≥ 0} (-1)^j/(j+1)^2 via partial sums S(K) = ∑_{j < K} 1/(j+1)^2 - 2 ∑_{m < K/2} 1/(2(m+1))^2
  have hnorm : Summable (fun j : Nat => ‖(-1 : ℂ) ^ j / ((j + 1 : Nat) : ℂ) ^ 2‖) := by
    refine hpos.summable.congr fun j => ?_
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow, Complex.norm_natCast]
  rw [hasSum_iff_tendsto_nat_of_summable_norm hnorm]
  have hpart : ∀ K : Nat,
      ∑ j ∈ range K, (-1 : ℂ) ^ j / ((j + 1 : Nat) : ℂ) ^ 2 =
        (∑ j ∈ range K, (1 : ℂ) / ((j + 1 : Nat) : ℂ) ^ 2) -
          2 * ∑ m ∈ range (K / 2), (1 : ℂ) / ((2 * (m + 1) : Nat) : ℂ) ^ 2 := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      rcases Nat.even_or_odd K with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hdiv1 : (m + m) / 2 = m := by omega
        have hdiv2 : (m + m + 1) / 2 = m := by omega
        have hpow : (-1 : ℂ) ^ (m + m) = 1 := Even.neg_one_pow ⟨m, rfl⟩
        rw [hdiv1, hdiv2, hpow]
        ring
      · have hdiv1 : (2 * m + 1) / 2 = m := by omega
        have hdiv2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
        have hpow : (-1 : ℂ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
        have hidx : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rw [hdiv1, hdiv2, Finset.sum_range_succ (fun x => (1 : ℂ) / ((2 * (x + 1) : Nat) : ℂ) ^ 2) m,
          hpow, hidx]
        ring
  have hhalf : Tendsto (fun K : Nat => K / 2) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (f := fun K : Nat => K / 2)
      (fun _ _ h => Nat.div_le_div_right h) (fun b => ⟨2 * b, by omega⟩)
  have hlim : Tendsto (fun K : Nat =>
      (∑ j ∈ range K, (1 : ℂ) / ((j + 1 : Nat) : ℂ) ^ 2) -
        2 * ∑ m ∈ range (K / 2), (1 : ℂ) / ((2 * (m + 1) : Nat) : ℂ) ^ 2) atTop
      (nhds ((Real.pi : ℂ) ^ 2 / 6 - 2 * ((Real.pi : ℂ) ^ 2 / 24))) :=
    hposC.tendsto_sum_nat.sub ((heven.tendsto_sum_nat.comp hhalf).const_mul 2)
  have hval : (Real.pi : ℂ) ^ 2 / 6 - 2 * ((Real.pi : ℂ) ^ 2 / 24) = (Real.pi : ℂ) ^ 2 / 12 := by ring
  rw [hval] at hlim
  exact hlim.congr fun K => (hpart K).symm

/-- Evaluation of `∫_0^N log(1 + e^{-uz}) du → π^2 / (12 * z)` as `N → ∞` on `0 < z.re`, `|z.im| ≤ z.re`. -/
lemma tendsto_integral_log_exp {z : ℂ} (hzre : 0 < z.re) (hzim : |z.im| ≤ z.re) :
    Tendsto (fun N : Nat => ∫ u in (0 : ℝ)..(N : ℝ), Complex.log (1 + Complex.exp (-(u : ℂ) * z)))
      atTop (nhds ((Real.pi : ℂ) ^ 2 / (12 * z))) := by
  have hz0 : z ≠ 0 := by intro h; rw [h, Complex.zero_re] at hzre; linarith
  -- For any 0 < ε ≤ N, compute ∫_ε^N log(1 + e^{-uz}) du = (1/z) ∑' j, (-1)^j/(j+1)^2 * (e^{-(j+1)εz} - e^{-(j+1)Nz})
  have hstep : ∀ {ε R : ℝ}, 0 < ε → ε ≤ R →
      ∫ u in ε..R, Complex.log (1 + Complex.exp (-(u : ℂ) * z)) =
        (1 / z) * ∑' j : Nat, (-1 : ℂ) ^ j / ((j + 1 : Nat) : ℂ) ^ 2 *
          (Complex.exp (-((j + 1 : Nat) : ℂ) * (ε : ℂ) * z) -
            Complex.exp (-((j + 1 : Nat) : ℂ) * (R : ℂ) * z)) := by
    intro ε R hε hεR
    rw [intervalIntegral.integral_of_le hεR]
    let g : Nat → ℝ → ℂ := fun j u =>
      (-1 : ℂ) ^ j / ((j + 1 : Nat) : ℂ) * Complex.exp (-((j + 1 : Nat) : ℂ) * (u : ℂ) * z)
    have hpt : ∀ u ∈ Set.Ioc ε R, Complex.log (1 + Complex.exp (-(u : ℂ) * z)) = ∑' j : Nat, g j u := by
      intro u hu
      have hu0 : 0 < u := lt_trans hε hu.1
      have hlt : ‖Complex.exp (-(u : ℂ) * z)‖ < 1 := by
        rw [Complex.norm_exp]
        have hre : (-(u : ℂ) * z).re = -u * z.re := by
          rw [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im]; ring
        rw [hre]; exact Real.exp_lt_one_iff.mpr (by nlinarith)
      rw [← (hasSum_clog_one_add hlt).tsum_eq]
      congr 1; funext j; unfold g
      rw [← Complex.exp_nat_mul,
        show ((j + 1 : Nat) : ℂ) * (-(u : ℂ) * z) = -((j + 1 : Nat) : ℂ) * (u : ℂ) * z by ring]
      ring
    have hg_int : ∀ j : Nat, Integrable (g j) (volume.restrict (Set.Ioc ε R)) := by
      intro j; exact (show Continuous (g j) by unfold g; fun_prop).integrableOn_Ioc
    have hg_sum : Summable (fun j : Nat => ∫ u in Set.Ioc ε R, ‖g j u‖) := by
      have hre_e : Real.exp (-ε * z.re) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      refine Summable.of_nonneg_of_le
        (fun j => setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _)
        (fun j => ?_)
        (((summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _)) hre_e).comp_injective
          (fun _ _ h => by dsimp only at h; omega : Function.Injective (fun j => j + 1))).mul_left (R - ε))
      have hle : ∀ u ∈ Set.Ioc ε R, ‖g j u‖ ≤ Real.exp (-ε * z.re) ^ (j + 1) := by
        intro u hu
        unfold g
        rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast,
          Complex.norm_exp, ← Real.exp_nat_mul]
        have hre : (-((j + 1 : Nat) : ℂ) * (u : ℂ) * z).re = -((j + 1 : Nat) : ℝ) * u * z.re := by
          have : -((j + 1 : Nat) : ℂ) * (u : ℂ) * z = ((-(((j + 1 : Nat) : ℝ) * u) : ℝ) : ℂ) * z := by
            push_cast; ring
          rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
        rw [hre]
        have h1 : (1 : ℝ) / ((j + 1 : Nat) : ℝ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast Nat.succ_pos j)]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
        have h2 : Real.exp (-((j + 1 : Nat) : ℝ) * u * z.re) ≤ Real.exp (((j + 1 : Nat) : ℝ) * (-ε * z.re)) := by
          apply Real.exp_le_exp.mpr
          have : 0 ≤ ((j + 1 : Nat) : ℝ) * z.re := by positivity
          nlinarith [hu.1]
        nlinarith [Real.exp_pos (-((j + 1 : Nat) : ℝ) * u * z.re)]
      calc ∫ u in Set.Ioc ε R, ‖g j u‖
          ≤ ∫ _u in Set.Ioc ε R, Real.exp (-ε * z.re) ^ (j + 1) :=
            setIntegral_mono_on (hg_int j).norm
              (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
              measurableSet_Ioc hle
        _ = (R - ε) * Real.exp (-ε * z.re) ^ (j + 1) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by linarith)]
    rw [setIntegral_congr_fun measurableSet_Ioc hpt, ← integral_tsum_of_summable_integral_norm hg_int hg_sum,
      ← tsum_mul_left]
    congr 1; funext j
    rw [← intervalIntegral.integral_of_le hεR]
    have hcoeff : -((j + 1 : Nat) : ℂ) * z ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero j)) hz0
    let F : ℝ → ℂ := fun u =>
      (-1 : ℂ) ^ j / ((j + 1 : Nat) : ℂ) *
        (Complex.exp (-((j + 1 : Nat) : ℂ) * (u : ℂ) * z) / (-((j + 1 : Nat) : ℂ) * z))
    have hderiv : ∀ u ∈ Set.uIcc ε R, HasDerivAt F (g j u) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ => -((j + 1 : Nat) : ℂ) * (t : ℂ) * z) (-((j + 1 : Nat) : ℂ) * z) u := by
        have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) u := by simpa using (hasDerivAt_id u).ofReal_comp
        have h0 := (hof.const_mul (-((j + 1 : Nat) : ℂ))).mul_const z
        simpa [mul_assoc] using h0
      have h2 := ((h1.cexp).div_const (-((j + 1 : Nat) : ℂ) * z)).const_mul ((-1 : ℂ) ^ j / ((j + 1 : Nat) : ℂ))
      convert h2 using 1
      unfold g
      rw [mul_div_cancel_right₀ _ hcoeff]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((show Continuous (g j) by unfold g; fun_prop).intervalIntegrable _ _)]
    unfold F
    field_simp
    ring
  -- Let ε → 0+ to get exact identity on [0, N] for N ≥ 1
  have hN_eq : ∀ N : Nat, 1 ≤ N →
      ∫ u in (0 : ℝ)..(N : ℝ), Complex.log (1 + Complex.exp (-(u : ℂ) * z)) =
        (1 / z) * ∑' j : Nat, (-1 : ℂ) ^ j / ((j + 1 : Nat) : ℂ) ^ 2 *
          (1 - Complex.exp (-((j + 1 : Nat) : ℂ) * (N : ℂ) * z)) := by
    intro N hN
    have hcont : ContinuousOn (fun u : ℝ => Complex.log (1 + Complex.exp (-(u : ℂ) * z))) (Set.Icc 0 (N : ℝ)) := by
      intro u hu
      have hu_re : 0 ≤ ((u : ℂ) * z).re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; simp; nlinarith [hu.1]
      have hu_im : |((u : ℂ) * z).im| ≤ ((u : ℂ) * z).re := by
        rw [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        simp only [zero_mul, sub_zero, add_zero, abs_mul, abs_of_nonneg hu.1]
        exact mul_le_mul_of_nonneg_left hzim hu.1
      have hslit : (1 + Complex.exp (-((u : ℂ) * z))) ∈ Complex.slitPlane :=
        one_add_exp_neg_mem_slitPlane hu_re hu_im
      have heq : (fun t : ℝ => Complex.log (1 + Complex.exp (-(t : ℂ) * z))) =
          fun t : ℝ => Complex.log (1 + Complex.exp (-((t : ℂ) * z))) := by
        funext t; congr 3; ring
      rw [heq]
      have h1 : HasDerivAt (fun t : ℝ => (1 : ℂ) + Complex.exp (-((t : ℂ) * z)))
          (Complex.exp (-((u : ℂ) * z)) * (-z)) u := by
        have h0 : HasDerivAt (fun t : ℝ => -((t : ℂ) * z)) (-z) u := by
          have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) u := by simpa using (hasDerivAt_id u).ofReal_comp
          have hneg := (hof.mul_const z).fun_neg
          rw [one_mul] at hneg
          exact hneg
        simpa using h0.cexp.const_add (1 : ℂ)
      exact (h1.clog_real hslit).continuousAt.continuousWithinAt
    -- Tendsto as ε = 1/(M+2) → 0+ of LHS and RHS
    have hLHS : Tendsto (fun M : Nat => ∫ u in ((1 : ℝ) / ((M + 2 : Nat) : ℝ))..(N : ℝ),
        Complex.log (1 + Complex.exp (-(u : ℂ) * z))) atTop
        (nhds (∫ u in (0 : ℝ)..(N : ℝ), Complex.log (1 + Complex.exp (-(u : ℂ) * z)))) := by
      have hbound_C : ∃ C : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) (N : ℝ),
          ‖Complex.log (1 + Complex.exp (-(u : ℂ) * z))‖ ≤ C := by
        have hcomp := isCompact_Icc (a := (0 : ℝ)) (b := (N : ℝ))
        obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont
        exact ⟨C, fun u hu => hC u hu⟩
      obtain ⟨C, hC⟩ := hbound_C
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun M : Nat => max C 0 * ((1 : ℝ) / ((M + 2 : Nat) : ℝ)))
        (fun _ => norm_nonneg _) (fun M => ?_) ?_
      · have hε0 : (0 : ℝ) ≤ 1 / ((M + 2 : Nat) : ℝ) := by positivity
        have hεN : (1 : ℝ) / ((M + 2 : Nat) : ℝ) ≤ (N : ℝ) := by
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have hM2 : (1 : ℝ) ≤ ((M + 2 : Nat) : ℝ) := by exact_mod_cast (show 1 ≤ M + 2 by omega)
          have h1 : (1 : ℝ) / ((M + 2 : Nat) : ℝ) ≤ 1 := div_le_one_of_le₀ hM2 (by positivity)
          linarith
        have hi_all : IntervalIntegrable (fun u : ℝ => Complex.log (1 + Complex.exp (-(u : ℂ) * z)))
            volume 0 (N : ℝ) := hcont.intervalIntegrable_of_Icc (by positivity)
        have hi_left := hi_all.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (by
          rw [Set.uIcc_of_le (by positivity)]; exact ⟨hε0, hεN⟩))
        have hi_right := hi_all.mono_set (Set.uIcc_subset_uIcc (by
          rw [Set.uIcc_of_le (by positivity)]; exact ⟨hε0, hεN⟩) Set.right_mem_uIcc)
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_left hi_right
        have hdiff : (∫ u in ((1 : ℝ) / ((M + 2 : Nat) : ℝ))..(N : ℝ), Complex.log (1 + Complex.exp (-(u : ℂ) * z))) -
            ∫ u in (0 : ℝ)..(N : ℝ), Complex.log (1 + Complex.exp (-(u : ℂ) * z)) =
            -(∫ u in (0 : ℝ)..((1 : ℝ) / ((M + 2 : Nat) : ℝ)), Complex.log (1 + Complex.exp (-(u : ℂ) * z))) := by
          rw [← hsplit]; ring
        rw [hdiff, norm_neg]
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := max C 0)
          (a := (0 : ℝ)) (b := 1 / ((M + 2 : Nat) : ℝ))
          (f := fun u : ℝ => Complex.log (1 + Complex.exp (-(u : ℂ) * z)))
          (fun u hu => by
            rw [Set.uIoc_of_le hε0] at hu
            exact le_trans (hC u ⟨le_of_lt hu.1, le_trans hu.2 hεN⟩) (le_max_left C 0))
        rw [sub_zero, abs_of_nonneg hε0] at hb
        exact hb
      · have h0 : Tendsto (fun M : Nat => (1 : ℝ) / ((M + 2 : Nat) : ℝ)) atTop (nhds 0) :=
          tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
        have h1 := h0.const_mul (max C 0)
        rw [mul_zero] at h1
        exact h1
    have hRHS : Tendsto (fun M : Nat => (1 / z) * ∑' j : Nat, (-1 : ℂ) ^ j / ((j + 1 : Nat) : ℂ) ^ 2 *
        (Complex.exp (-((j + 1 : Nat) : ℂ) * (((1 : ℝ) / ((M + 2 : Nat) : ℝ) : ℝ) : ℂ) * z) -
          Complex.exp (-((j + 1 : Nat) : ℂ) * (N : ℂ) * z))) atTop
        (nhds ((1 / z) * ∑' j : Nat, (-1 : ℂ) ^ j / ((j + 1 : Nat) : ℂ) ^ 2 *
          (1 - Complex.exp (-((j + 1 : Nat) : ℂ) * (N : ℂ) * z)))) := by
      apply Tendsto.const_mul
      have hdom : Summable (fun j : Nat => (2 : ℝ) / ((j + 1 : Nat) : ℝ) ^ 2) := by
        have h := (hasSum_nat_add_iff' 1 (f := fun n : Nat => (1 : ℝ) / (n : ℝ) ^ 2)).mpr hasSum_zeta_two
        exact (h.summable.mul_left 2).congr fun j => mul_one_div 2 _
      refine tendsto_tsum_of_dominated_convergence hdom (fun j => ?_) ?_
      · apply Tendsto.const_mul
        apply Tendsto.sub_const
        have h0 : Tendsto (fun M : Nat => (((1 : ℝ) / ((M + 2 : Nat) : ℝ) : ℝ) : ℂ)) atTop (nhds 0) := by
          have h0_real : Tendsto (fun M : Nat => (1 : ℝ) / ((M + 2 : Nat) : ℝ)) atTop (nhds 0) :=
            tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
          have h0' := (Complex.continuous_ofReal.tendsto 0).comp h0_real
          simp only [Function.comp_def, Complex.ofReal_zero] at h0'
          exact h0'
        have harg : Tendsto (fun M : Nat => -((j + 1 : Nat) : ℂ) *
            (((1 : ℝ) / ((M + 2 : Nat) : ℝ) : ℝ) : ℂ) * z) atTop (nhds 0) := by
          have h1 := (h0.const_mul (-((j + 1 : Nat) : ℂ))).mul_const z
          rw [mul_zero, zero_mul] at h1
          exact h1
        have hexp := (Complex.continuous_exp.tendsto 0).comp harg
        simp only [Function.comp_def, Complex.exp_zero] at hexp
        exact hexp
      · filter_upwards with M j
        rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow, Complex.norm_natCast]
        have h1 : ‖Complex.exp (-((j + 1 : Nat) : ℂ) * (((1 : ℝ) / ((M + 2 : Nat) : ℝ) : ℝ) : ℂ) * z)‖ ≤ 1 := by
          rw [Complex.norm_exp]
          apply Real.exp_le_one_iff.mpr
          have : (-((j + 1 : Nat) : ℂ) * (((1 : ℝ) / ((M + 2 : Nat) : ℝ) : ℝ) : ℂ) * z).re =
              -((j + 1 : Nat) : ℝ) * (1 / ((M + 2 : Nat) : ℝ)) * z.re := by
            have h : -((j + 1 : Nat) : ℂ) * (((1 : ℝ) / ((M + 2 : Nat) : ℝ) : ℝ) : ℂ) * z =
                ((-(((j + 1 : Nat) : ℝ) * (1 / ((M + 2 : Nat) : ℝ))) : ℝ) : ℂ) * z := by push_cast; ring
            rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
          rw [this]; have : 0 ≤ ((j + 1 : Nat) : ℝ) * (1 / ((M + 2 : Nat) : ℝ)) * z.re := by positivity
          linarith
        have h2 : ‖Complex.exp (-((j + 1 : Nat) : ℂ) * (N : ℂ) * z)‖ ≤ 1 := by
          rw [Complex.norm_exp]
          apply Real.exp_le_one_iff.mpr
          have : (-((j + 1 : Nat) : ℂ) * (N : ℂ) * z).re = -((j + 1 : Nat) : ℝ) * (N : ℝ) * z.re := by
            have h : -((j + 1 : Nat) : ℂ) * (N : ℂ) * z =
                ((-(((j + 1 : Nat) : ℝ) * (N : ℝ)) : ℝ) : ℂ) * z := by push_cast; ring
            rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
          rw [this]; have : 0 ≤ ((j + 1 : Nat) : ℝ) * (N : ℝ) * z.re := by positivity
          linarith
        have htri : ‖Complex.exp (-((j + 1 : Nat) : ℂ) * (((1 : ℝ) / ((M + 2 : Nat) : ℝ) : ℝ) : ℂ) * z) -
            Complex.exp (-((j + 1 : Nat) : ℂ) * (N : ℂ) * z)‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith)
        have hpos : (0 : ℝ) ≤ 1 / ((j + 1 : Nat) : ℝ) ^ 2 := by positivity
        calc 1 / ((j + 1 : Nat) : ℝ) ^ 2 * _ ≤ 1 / ((j + 1 : Nat) : ℝ) ^ 2 * 2 :=
              mul_le_mul_of_nonneg_left htri hpos
          _ = 2 / ((j + 1 : Nat) : ℝ) ^ 2 := by ring
    have heq_seq : ∀ M : Nat,
        ∫ u in ((1 : ℝ) / ((M + 2 : Nat) : ℝ))..(N : ℝ), Complex.log (1 + Complex.exp (-(u : ℂ) * z)) =
        (1 / z) * ∑' j : Nat, (-1 : ℂ) ^ j / ((j + 1 : Nat) : ℂ) ^ 2 *
          (Complex.exp (-((j + 1 : Nat) : ℂ) * (((1 : ℝ) / ((M + 2 : Nat) : ℝ) : ℝ) : ℂ) * z) -
            Complex.exp (-((j + 1 : Nat) : ℂ) * (N : ℂ) * z)) := by
      intro M
      have hε : (0 : ℝ) < 1 / ((M + 2 : Nat) : ℝ) := by positivity
      have hεN : (1 : ℝ) / ((M + 2 : Nat) : ℝ) ≤ (N : ℝ) := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hM2 : (1 : ℝ) ≤ ((M + 2 : Nat) : ℝ) := by exact_mod_cast (show 1 ≤ M + 2 by omega)
        have h1 : (1 : ℝ) / ((M + 2 : Nat) : ℝ) ≤ 1 := div_le_one_of_le₀ hM2 (by positivity)
        linarith
      exact hstep hε hεN
    exact tendsto_nhds_unique (hLHS.congr heq_seq) hRHS
  -- Now let N → ∞ in hN_eq!
  have hlim : Tendsto (fun N : Nat => (1 / z) * ∑' j : Nat, (-1 : ℂ) ^ j / ((j + 1 : Nat) : ℂ) ^ 2 *
      (1 - Complex.exp (-((j + 1 : Nat) : ℂ) * (N : ℂ) * z))) atTop
      (nhds ((1 / z) * ((Real.pi : ℂ) ^ 2 / 12))) := by
    apply Tendsto.const_mul
    rw [← hasSum_alt_zeta_two.tsum_eq]
    have hdom : Summable (fun j : Nat => (2 : ℝ) / ((j + 1 : Nat) : ℝ) ^ 2) := by
      have h := (hasSum_nat_add_iff' 1 (f := fun n : Nat => (1 : ℝ) / (n : ℝ) ^ 2)).mpr hasSum_zeta_two
      exact (h.summable.mul_left 2).congr fun j => mul_one_div 2 _
    refine tendsto_tsum_of_dominated_convergence hdom (fun j => ?_) ?_
    · have h1 : Tendsto (fun N : Nat => Complex.exp (-((j + 1 : Nat) : ℂ) * (N : ℂ) * z)) atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hlt : Real.exp (-((j + 1 : Nat) : ℝ) * z.re) < 1 := by
          apply Real.exp_lt_one_iff.mpr
          have : 0 < ((j + 1 : Nat) : ℝ) * z.re := by positivity
          linarith
        have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt (Real.exp_pos _)) hlt
        refine hpow.congr fun N => ?_
        rw [Complex.norm_exp, ← Real.exp_nat_mul]
        congr 1
        have h : -((j + 1 : Nat) : ℂ) * (N : ℂ) * z =
            ((-(((j + 1 : Nat) : ℝ) * (N : ℝ)) : ℝ) : ℂ) * z := by push_cast; ring
        rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      have h2 := ((tendsto_const_nhds (x := (1 : ℂ))).sub h1).const_mul ((-1 : ℂ) ^ j / ((j + 1 : Nat) : ℂ) ^ 2)
      simp only [sub_zero, mul_one] at h2
      exact h2
    · filter_upwards with N j
      rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow, Complex.norm_natCast]
      have h2 : ‖Complex.exp (-((j + 1 : Nat) : ℂ) * (N : ℂ) * z)‖ ≤ 1 := by
        rw [Complex.norm_exp]
        apply Real.exp_le_one_iff.mpr
        have h : -((j + 1 : Nat) : ℂ) * (N : ℂ) * z =
            ((-(((j + 1 : Nat) : ℝ) * (N : ℝ)) : ℝ) : ℂ) * z := by push_cast; ring
        rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        have : 0 ≤ ((j + 1 : Nat) : ℝ) * (N : ℝ) * z.re := by positivity
        linarith
      have htri : ‖(1 : ℂ) - Complex.exp (-((j + 1 : Nat) : ℂ) * (N : ℂ) * z)‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
      calc 1 / ((j + 1 : Nat) : ℝ) ^ 2 * _ ≤ 1 / ((j + 1 : Nat) : ℝ) ^ 2 * 2 :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ = 2 / ((j + 1 : Nat) : ℝ) ^ 2 := by ring
  have htarget : (1 / z) * ((Real.pi : ℂ) ^ 2 / 12) = (Real.pi : ℂ) ^ 2 / (12 * z) := by field_simp
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  exact (hN_eq N hN).symm

/-- Trapezoid identity on `[0, 1]`: `(h 0 + h 1)/2 - ∫_0^1 h = ∫_0^1 (s(1 - s)/2) * h''(s) ds`. -/
private lemma trapezoid_rule {h h' h'' : ℝ → ℂ}
    (hh : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h (h' s) s)
    (hh' : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h' (h'' s) s)
    (hh'' : ContinuousOn h'' (Set.Icc 0 1)) :
    (h 0 + h 1) / 2 - ∫ s in (0 : ℝ)..1, h s =
      ∫ s in (0 : ℝ)..1, (((s * (1 - s) / 2 : ℝ) : ℂ) * h'' s) := by
  have hi_h' : IntervalIntegrable h' volume 0 1 :=
    (ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1) fun s hs =>
      (hh' s (by rwa [Set.uIcc_of_le (by norm_num)])).continuousAt.continuousWithinAt)
  have hi_h'' : IntervalIntegrable h'' volume 0 1 := hh''.intervalIntegrable_of_Icc (by norm_num)
  -- 1st IBP: u(s) = s(1-s)/2, u'(s) = 1/2 - s, v = h', v' = h''
  have hu1 : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => ((t * (1 - t) / 2 : ℝ) : ℂ)) (((1 / 2 - s : ℝ) : ℂ)) s := by
    intro s _
    have hR : HasDerivAt (fun t : ℝ => t * (1 - t) / 2) (1 / 2 - s) s := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1 : ℝ) s := (hasDerivAt_id s).const_sub (1 : ℝ)
      have h1 := ((hasDerivAt_id' s).fun_mul hsub).div_const (2 : ℝ)
      rwa [show (1 * (1 - s) + s * -1) / (2 : ℝ) = 1 / 2 - s by ring] at h1
    exact hR.ofReal_comp
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu1 hh'
    ((by fun_prop : Continuous fun s : ℝ => ((1 / 2 - s : ℝ) : ℂ)).intervalIntegrable 0 1) hi_h''
  simp only [mul_zero, zero_mul, sub_self, zero_div, Complex.ofReal_zero, sub_zero, zero_sub] at hibp1
  -- 2nd IBP: u(s) = 1/2 - s, u'(s) = -1, v = h, v' = h'
  have hu2 : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => ((1 / 2 - t : ℝ) : ℂ)) (-1 : ℂ) s := by
    intro s _
    have hR : HasDerivAt (fun t : ℝ => 1 / 2 - t) (-1 : ℝ) s :=
      (hasDerivAt_id s).const_sub (1 / 2 : ℝ)
    simpa using hR.ofReal_comp
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu2 hh
    (continuous_const.intervalIntegrable 0 1) hi_h'
  have hneg : ∫ s in (0 : ℝ)..1, (-1 : ℂ) * h s = -(∫ s in (0 : ℝ)..1, h s) := by
    rw [intervalIntegral.integral_const_mul]; ring
  rw [hneg] at hibp2
  rw [hibp1, hibp2]
  push_cast
  ring

/-- **First-order Euler–Maclaurin bound on `logP z`**: for `0 < z.re` and `|z.im| ≤ z.re`,
`‖logP z - (π^2 / (12 * z) - Real.log 2 / 2)‖ ≤ ‖z‖`. -/
theorem norm_logP_asymp {z : ℂ} (hzre : 0 < z.re) (hzim : |z.im| ≤ z.re) :
    ‖logP z - ((Real.pi : ℂ) ^ 2 / (12 * z) - ((Real.log 2 : ℝ) : ℂ) / 2)‖ ≤ ‖z‖ := by
  -- For each m ≥ 0, apply trapezoid_rule to h_m(s) = log(1 + exp(-(m + s) * z))
  have hm_bound : ∀ m : Nat,
      ‖(Complex.log (1 + Complex.exp (-(m : ℂ) * z)) +
          Complex.log (1 + Complex.exp (-((m + 1 : Nat) : ℂ) * z))) / 2 -
        ∫ u in (m : ℝ)..((m + 1 : Nat) : ℝ), Complex.log (1 + Complex.exp (-(u : ℂ) * z))‖ ≤
      (‖z‖ ^ 2 / 2) * ∫ u in (m : ℝ)..((m + 1 : Nat) : ℝ), Real.exp (-u * z.re) := by
    intro m
    let h : ℝ → ℂ := fun s => Complex.log (1 + Complex.exp (-((m : ℂ) + (s : ℂ)) * z))
    let h' : ℝ → ℂ := fun s =>
      -z * Complex.exp (-((m : ℂ) + (s : ℂ)) * z) / (1 + Complex.exp (-((m : ℂ) + (s : ℂ)) * z))
    let h'' : ℝ → ℂ := fun s =>
      z ^ 2 * Complex.exp (-((m : ℂ) + (s : ℂ)) * z) / (1 + Complex.exp (-((m : ℂ) + (s : ℂ)) * z)) ^ 2
    have hre_ge : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 / 2 : ℝ) ≤ (1 + Complex.exp (-((m : ℂ) + (s : ℂ)) * z)).re := by
      intro s hs
      have hw : -((m : ℂ) + (s : ℂ)) * z = -((((m : ℝ) + s : ℝ) : ℂ) * z) := by push_cast; ring
      rw [hw]
      have hms : 0 ≤ (m : ℝ) + s := by linarith [Nat.cast_nonneg (α := ℝ) m, hs.1]
      apply one_add_exp_neg_re_ge_half
      · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; simp; nlinarith
      · rw [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        simp only [zero_mul, sub_zero, add_zero, abs_mul, abs_of_nonneg hms]
        exact mul_le_mul_of_nonneg_left hzim hms
    have hslit : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 + Complex.exp (-((m : ℂ) + (s : ℂ)) * z)) ∈ Complex.slitPlane := fun s hs => by
      rw [Complex.mem_slitPlane_iff]; left; linarith [hre_ge s hs]
    have hne : ∀ s ∈ Set.Icc (0 : ℝ) 1, 1 + Complex.exp (-((m : ℂ) + (s : ℂ)) * z) ≠ 0 :=
      fun s hs => Complex.slitPlane_ne_zero (hslit s hs)
    have hh : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h (h' s) s := by
      intro s hs
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      have harg : HasDerivAt (fun t : ℝ => -((m : ℂ) + (t : ℂ)) * z) (-z) s := by
        have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := by simpa using (hasDerivAt_id s).ofReal_comp
        have h1 := ((hof.const_add (m : ℂ)).neg).mul_const z
        simpa using h1
      have h1 := (harg.cexp).const_add (1 : ℂ)
      have h2 := h1.clog_real (hslit s hs)
      convert h2 using 1
      unfold h'; ring
    have hh' : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt h' (h'' s) s := by
      intro s hs
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      have harg : HasDerivAt (fun t : ℝ => -((m : ℂ) + (t : ℂ)) * z) (-z) s := by
        have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := by simpa using (hasDerivAt_id s).ofReal_comp
        have h1 := ((hof.const_add (m : ℂ)).neg).mul_const z
        simpa using h1
      have hnum := (harg.cexp).const_mul (-z)
      have hden := (harg.cexp).const_add (1 : ℂ)
      have hq := hnum.div hden (hne s hs)
      convert hq using 1
      unfold h''; ring
    have hh''_cont : ContinuousOn h'' (Set.Icc 0 1) := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => pow_ne_zero 2 (hne s hs)
    have htrap := trapezoid_rule hh hh' hh''_cont
    have hint_shift : ∫ s in (0 : ℝ)..1, h s =
        ∫ u in (m : ℝ)..((m + 1 : Nat) : ℝ), Complex.log (1 + Complex.exp (-(u : ℂ) * z)) := by
      have := intervalIntegral.integral_comp_add_left (f := fun u : ℝ => Complex.log (1 + Complex.exp (-(u : ℂ) * z)))
        (m : ℝ) (a := (0 : ℝ)) (b := 1)
      have hrew : (fun s : ℝ => Complex.log (1 + Complex.exp (-(((m : ℝ) + s : ℝ) : ℂ) * z))) = h := by
        funext s; unfold h; push_cast; rfl
      rw [hrew, add_zero] at this
      simpa [Nat.cast_add, Nat.cast_one] using this
    have h0 : h 0 = Complex.log (1 + Complex.exp (-(m : ℂ) * z)) := by unfold h; simp
    have h1 : h 1 = Complex.log (1 + Complex.exp (-((m + 1 : Nat) : ℂ) * z)) := by
      unfold h; push_cast; rfl
    rw [← h0, ← h1, ← hint_shift, htrap]
    -- Bound ‖∫_0^1 (s(1-s)/2) * h''(s) ds‖ ≤ (‖z‖^2 / 2) * ∫_0^1 exp(-(m+s)*z.re) ds
    have hle_pt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖((s * (1 - s) / 2 : ℝ) : ℂ) * h'' s‖ ≤ (‖z‖ ^ 2 / 2) * Real.exp (-((m : ℝ) + s) * z.re) := by
      intro s hs
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [hs.1, hs.2])]
      have hs14 : s * (1 - s) / 2 ≤ 1 / 8 := by nlinarith [sq_nonneg (s - 1 / 2)]
      unfold h''
      rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_exp]
      have hre_e : (-((m : ℂ) + (s : ℂ)) * z).re = -((m : ℝ) + s) * z.re := by
        have h : -((m : ℂ) + (s : ℂ)) * z = ((-((m : ℝ) + s) : ℝ) : ℂ) * z := by push_cast; ring
        rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hre_e]
      have hden : (1 / 4 : ℝ) ≤ ‖1 + Complex.exp (-((m : ℂ) + (s : ℂ)) * z)‖ ^ 2 := by
        have h12 : (1 / 2 : ℝ) ≤ ‖1 + Complex.exp (-((m : ℂ) + (s : ℂ)) * z)‖ :=
          le_trans (hre_ge s hs) (Complex.re_le_norm _)
        nlinarith
      have hquot : ‖z‖ ^ 2 * Real.exp (-((m : ℝ) + s) * z.re) /
          ‖1 + Complex.exp (-((m : ℂ) + (s : ℂ)) * z)‖ ^ 2 ≤
          4 * ‖z‖ ^ 2 * Real.exp (-((m : ℝ) + s) * z.re) := by
        rw [div_le_iff₀ (by linarith)]
        calc ‖z‖ ^ 2 * Real.exp (-((m : ℝ) + s) * z.re)
            = (‖z‖ ^ 2 * Real.exp (-((m : ℝ) + s) * z.re)) * (4 * (1 / 4)) := by ring
          _ ≤ (‖z‖ ^ 2 * Real.exp (-((m : ℝ) + s) * z.re)) *
                (4 * ‖1 + Complex.exp (-((m : ℂ) + (s : ℂ)) * z)‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 4 * ‖z‖ ^ 2 * Real.exp (-((m : ℝ) + s) * z.re) *
                ‖1 + Complex.exp (-((m : ℂ) + (s : ℂ)) * z)‖ ^ 2 := by ring
      calc (s * (1 - s) / 2) * (‖z‖ ^ 2 * Real.exp (-((m : ℝ) + s) * z.re) /
              ‖1 + Complex.exp (-((m : ℂ) + (s : ℂ)) * z)‖ ^ 2)
          ≤ (1 / 8) * (4 * ‖z‖ ^ 2 * Real.exp (-((m : ℝ) + s) * z.re)) :=
            mul_le_mul hs14 hquot (by positivity) (by norm_num)
        _ = (‖z‖ ^ 2 / 2) * Real.exp (-((m : ℝ) + s) * z.re) := by ring
    have hint_norm : ‖∫ s in (0 : ℝ)..1, (((s * (1 - s) / 2 : ℝ) : ℂ) * h'' s)‖ ≤
        ∫ s in (0 : ℝ)..1, (‖z‖ ^ 2 / 2) * Real.exp (-((m : ℝ) + s) * z.re) := by
      refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)).trans ?_
      refine intervalIntegral.integral_mono_on (by norm_num)
        (((by fun_prop : ContinuousOn (fun s : ℝ => ((s * (1 - s) / 2 : ℝ) : ℂ)) (Set.Icc 0 1)).mul hh''_cont).norm.intervalIntegrable_of_Icc (by norm_num))
        ((by fun_prop : Continuous fun s : ℝ => (‖z‖ ^ 2 / 2) * Real.exp (-((m : ℝ) + s) * z.re)).intervalIntegrable 0 1)
        hle_pt
    have hexp_shift : ∫ s in (0 : ℝ)..1, (‖z‖ ^ 2 / 2) * Real.exp (-((m : ℝ) + s) * z.re) =
        (‖z‖ ^ 2 / 2) * ∫ u in (m : ℝ)..((m + 1 : Nat) : ℝ), Real.exp (-u * z.re) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have := intervalIntegral.integral_comp_add_left (f := fun u : ℝ => Real.exp (-u * z.re))
        (m : ℝ) (a := (0 : ℝ)) (b := 1)
      simpa [Nat.cast_add, Nat.cast_one] using this
    exact hint_norm.trans_eq hexp_shift
  -- Sum m = 0..N-1 to get partial sum bound ≤ ‖z‖^2 / (2 * z.re) ≤ ‖z‖, then take N → ∞!
  have hpartial : ∀ N : Nat, 1 ≤ N →
      ‖(((Real.log 2 : ℝ) : ℂ) / 2 +
          ∑ m ∈ range (N - 1), Complex.log (1 + Complex.exp (-((m + 1 : Nat) : ℂ) * z)) +
          Complex.log (1 + Complex.exp (-(N : ℂ) * z)) / 2) -
        ∫ u in (0 : ℝ)..(N : ℝ), Complex.log (1 + Complex.exp (-(u : ℂ) * z))‖ ≤ ‖z‖ := by
    intro N hN
    -- Telescoping sum of (h_m(0) + h_m(1))/2
    have htele : ∑ m ∈ range N, (Complex.log (1 + Complex.exp (-(m : ℂ) * z)) +
        Complex.log (1 + Complex.exp (-((m + 1 : Nat) : ℂ) * z))) / 2 =
        ((Real.log 2 : ℝ) : ℂ) / 2 +
          ∑ m ∈ range (N - 1), Complex.log (1 + Complex.exp (-((m + 1 : Nat) : ℂ) * z)) +
          Complex.log (1 + Complex.exp (-(N : ℂ) * z)) / 2 := by
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      clear hN
      simp only [Nat.add_sub_cancel]
      induction M with
      | zero =>
        simp only [Nat.zero_add, range_one, sum_singleton, Nat.cast_zero, neg_zero, zero_mul,
          Complex.exp_zero, range_zero, sum_empty, add_zero, Nat.cast_one]
        have hlog2 : Complex.log (1 + 1 : ℂ) = ((Real.log 2 : ℝ) : ℂ) := by
          rw [show (1 + 1 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.ofReal_log (by norm_num)]
        rw [hlog2]; ring
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
        push_cast; ring
    have hint_sum : ∑ m ∈ range N, ∫ u in (m : ℝ)..((m + 1 : Nat) : ℝ),
          Complex.log (1 + Complex.exp (-(u : ℂ) * z)) =
        ∫ u in (0 : ℝ)..(N : ℝ), Complex.log (1 + Complex.exp (-(u : ℂ) * z)) := by
      have hcont : ∀ m : Nat, IntervalIntegrable
          (fun u : ℝ => Complex.log (1 + Complex.exp (-(u : ℂ) * z))) volume (m : ℝ) ((m + 1 : Nat) : ℝ) := by
        intro m
        refine ContinuousOn.intervalIntegrable_of_Icc (by push_cast; linarith) fun u hu => ?_
        have hu0 : 0 ≤ u := le_trans (Nat.cast_nonneg m) hu.1
        have hu_re : 0 ≤ ((u : ℂ) * z).re := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; simp; nlinarith
        have hu_im : |((u : ℂ) * z).im| ≤ ((u : ℂ) * z).re := by
          rw [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
          simp only [zero_mul, sub_zero, add_zero, abs_mul, abs_of_nonneg hu0]
          exact mul_le_mul_of_nonneg_left hzim hu0
        have hslit := one_add_exp_neg_mem_slitPlane hu_re hu_im
        have heq : (fun t : ℝ => Complex.log (1 + Complex.exp (-(t : ℂ) * z))) =
            fun t : ℝ => Complex.log (1 + Complex.exp (-((t : ℂ) * z))) := by
          funext t; congr 3; ring
        rw [heq]
        have h1 : HasDerivAt (fun t : ℝ => (1 : ℂ) + Complex.exp (-((t : ℂ) * z)))
            (Complex.exp (-((u : ℂ) * z)) * (-z)) u := by
          have h0 : HasDerivAt (fun t : ℝ => -((t : ℂ) * z)) (-z) u := by
            have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) u := by simpa using (hasDerivAt_id u).ofReal_comp
            have hneg := (hof.mul_const z).fun_neg
            rw [one_mul] at hneg
            exact hneg
          simpa using h0.cexp.const_add (1 : ℂ)
        exact (h1.clog_real hslit).continuousAt.continuousWithinAt
      exact (by simpa only [Nat.cast_zero] using
        intervalIntegral.sum_integral_adjacent_intervals (a := fun m : Nat => (m : ℝ)) (fun m _ => hcont m))
    have hexp_sum : ∑ m ∈ range N, ∫ u in (m : ℝ)..((m + 1 : Nat) : ℝ), Real.exp (-u * z.re) =
        ∫ u in (0 : ℝ)..(N : ℝ), Real.exp (-u * z.re) := by
      simpa only [Nat.cast_zero] using
        intervalIntegral.sum_integral_adjacent_intervals (a := fun m : Nat => (m : ℝ)) fun m _ =>
          (by fun_prop : Continuous fun u : ℝ => Real.exp (-u * z.re)).intervalIntegrable _ _
    have hexp_int : ∫ u in (0 : ℝ)..(N : ℝ), Real.exp (-u * z.re) ≤ 1 / z.re := by
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (N : ℝ),
          HasDerivAt (fun t : ℝ => -Real.exp (-t * z.re) / z.re) (Real.exp (-u * z.re)) u := by
        intro u _
        have h1 : HasDerivAt (fun t : ℝ => -t * z.re) (-z.re) u := by
          simpa using (hasDerivAt_id u).neg.mul_const z.re
        have h2 := (h1.exp.fun_neg).div_const z.re
        convert h2 using 1; field_simp [ne_of_gt hzre]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun u : ℝ => Real.exp (-u * z.re)).intervalIntegrable 0 (N : ℝ))]
      simp only [neg_zero, zero_mul, Real.exp_zero]
      have hpos : 0 ≤ Real.exp (-(N : ℝ) * z.re) / z.re := by positivity
      linarith [show -Real.exp (-(N : ℝ) * z.re) / z.re - -1 / z.re =
        1 / z.re - Real.exp (-(N : ℝ) * z.re) / z.re by ring]
    rw [← htele, ← hint_sum, ← Finset.sum_sub_distrib]
    calc ‖∑ m ∈ range N, ((Complex.log (1 + Complex.exp (-(m : ℂ) * z)) +
            Complex.log (1 + Complex.exp (-((m + 1 : Nat) : ℂ) * z))) / 2 -
            ∫ u in (m : ℝ)..((m + 1 : Nat) : ℝ), Complex.log (1 + Complex.exp (-(u : ℂ) * z)))‖
        ≤ ∑ m ∈ range N, ‖(Complex.log (1 + Complex.exp (-(m : ℂ) * z)) +
            Complex.log (1 + Complex.exp (-((m + 1 : Nat) : ℂ) * z))) / 2 -
            ∫ u in (m : ℝ)..((m + 1 : Nat) : ℝ), Complex.log (1 + Complex.exp (-(u : ℂ) * z))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ range N, (‖z‖ ^ 2 / 2) * ∫ u in (m : ℝ)..((m + 1 : Nat) : ℝ), Real.exp (-u * z.re) :=
          Finset.sum_le_sum fun m _ => hm_bound m
      _ = (‖z‖ ^ 2 / 2) * ∑ m ∈ range N, ∫ u in (m : ℝ)..((m + 1 : Nat) : ℝ), Real.exp (-u * z.re) :=
          (Finset.mul_sum _ _ _).symm
      _ = (‖z‖ ^ 2 / 2) * ∫ u in (0 : ℝ)..(N : ℝ), Real.exp (-u * z.re) := by rw [hexp_sum]
      _ ≤ (‖z‖ ^ 2 / 2) * (1 / z.re) := mul_le_mul_of_nonneg_left hexp_int (by positivity)
      _ ≤ ‖z‖ := by
          have hnorm_sq : ‖z‖ ^ 2 ≤ 2 * z.re ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            nlinarith [(abs_le.mp hzim).1, (abs_le.mp hzim).2]
          have hnorm_le : ‖z‖ ≤ 2 * z.re := by nlinarith [norm_nonneg z]
          rw [show ‖z‖ ^ 2 / 2 * (1 / z.re) = ‖z‖ * (‖z‖ / (2 * z.re)) by field_simp]
          have hrat : ‖z‖ / (2 * z.re) ≤ 1 := by rw [div_le_one (by linarith)]; exact hnorm_le
          nlinarith [norm_nonneg z]
  -- Pass to limit N → ∞!
  have hlim_sum : Tendsto (fun N : Nat => ∑ m ∈ range (N - 1),
      Complex.log (1 + Complex.exp (-((m + 1 : Nat) : ℂ) * z))) atTop (nhds (logP z)) :=
    ((summable_logP_term hzre).hasSum.tendsto_sum_nat).comp
      (tendsto_atTop_atTop_of_monotone (f := fun N : Nat => N - 1)
        (fun _ _ h => by dsimp only; omega) (fun b => ⟨b + 1, by omega⟩))
  have hlim_last : Tendsto (fun N : Nat => Complex.log (1 + Complex.exp (-(N : ℂ) * z)) / 2) atTop (nhds 0) := by
    have h0 : Tendsto (fun N : Nat => Complex.exp (-(N : ℂ) * z)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlt : Real.exp (-z.re) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      refine (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt (Real.exp_pos _)) hlt).congr fun N => ?_
      rw [Complex.norm_exp, ← Real.exp_nat_mul]
      congr 1
      have h : -(N : ℂ) * z = ((-(N : ℝ) : ℝ) : ℂ) * z := by push_cast; ring
      rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hlog : Tendsto (fun N : Nat => Complex.log (1 + Complex.exp (-(N : ℂ) * z))) atTop (nhds 0) := by
      have h1 : Tendsto (fun N : Nat => (1 : ℂ) + Complex.exp (-(N : ℂ) * z)) atTop (nhds 1) := by
        simpa using h0.const_add (1 : ℂ)
      have hcont : ContinuousAt Complex.log (1 : ℂ) :=
        (Complex.hasDerivAt_log (by rw [Complex.mem_slitPlane_iff]; left; norm_num)).continuousAt
      have h2 := hcont.tendsto.comp h1
      simp only [Function.comp_def, Complex.log_one] at h2
      exact h2
    simpa using hlog.div_const 2
  have hlim_int := tendsto_integral_log_exp hzre hzim
  have hlim_tot : Tendsto (fun N : Nat =>
      ‖(((Real.log 2 : ℝ) : ℂ) / 2 +
          ∑ m ∈ range (N - 1), Complex.log (1 + Complex.exp (-((m + 1 : Nat) : ℂ) * z)) +
          Complex.log (1 + Complex.exp (-(N : ℂ) * z)) / 2) -
        ∫ u in (0 : ℝ)..(N : ℝ), Complex.log (1 + Complex.exp (-(u : ℂ) * z))‖) atTop
      (nhds ‖logP z - ((Real.pi : ℂ) ^ 2 / (12 * z) - ((Real.log 2 : ℝ) : ℂ) / 2)‖) := by
    have h1 := (((tendsto_const_nhds (x := ((Real.log 2 : ℝ) : ℂ) / 2)).add hlim_sum).add hlim_last).sub hlim_int
    have heq : (((Real.log 2 : ℝ) : ℂ) / 2 + logP z + 0) - (Real.pi : ℂ) ^ 2 / (12 * z) =
        logP z - ((Real.pi : ℂ) ^ 2 / (12 * z) - ((Real.log 2 : ℝ) : ℂ) / 2) := by ring
    rw [heq] at h1
    exact h1.norm
  exact le_of_tendsto hlim_tot (Filter.eventually_atTop.mpr ⟨1, hpartial⟩)

/-! ## Section 4: Elementary minor-arc bound on `‖P_cplx (exp (-t + I * θ))‖` -/

/-- Exact factor identity:
`‖1 + exp(-a + I*φ)‖^2 = (1 + exp(-a))^2 * (1 - 4*exp(-a)/(1 + exp(-a))^2 * sin(φ/2)^2)`. -/
private lemma norm_one_add_exp_sq (a φ : ℝ) :
    ‖(1 : ℂ) + Complex.exp (-(a : ℂ) + Complex.I * (φ : ℂ))‖ ^ 2 =
      (1 + Real.exp (-a)) ^ 2 - 4 * Real.exp (-a) * Real.sin (φ / 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (1 + Complex.exp (-(a : ℂ) + Complex.I * (φ : ℂ))).re = 1 + Real.exp (-a) * Real.cos φ := by
    rw [Complex.add_re, Complex.one_re, Complex.exp_re]; simp
  have him : (1 + Complex.exp (-(a : ℂ) + Complex.I * (φ : ℂ))).im = Real.exp (-a) * Real.sin φ := by
    rw [Complex.add_im, Complex.one_im, Complex.exp_im]; simp
  rw [hre, him]
  have hcos : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
    have h := Real.cos_two_mul (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at h
    have hsc := Real.sin_sq_add_cos_sq (φ / 2)
    linarith
  have hsc2 := Real.sin_sq_add_cos_sq φ
  calc (1 + Real.exp (-a) * Real.cos φ) * (1 + Real.exp (-a) * Real.cos φ) +
          Real.exp (-a) * Real.sin φ * (Real.exp (-a) * Real.sin φ)
      = 1 + 2 * Real.exp (-a) * Real.cos φ + Real.exp (-a) ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
    _ = 1 + 2 * Real.exp (-a) * (1 - 2 * Real.sin (φ / 2) ^ 2) + Real.exp (-a) ^ 2 * 1 := by rw [hsc2, hcos]
    _ = (1 + Real.exp (-a)) ^ 2 - 4 * Real.exp (-a) * Real.sin (φ / 2) ^ 2 := by ring

/-- Single-factor upper bound:
`‖1 + exp(-a + I*φ)‖ ≤ (1 + exp(-a)) * exp (-2*exp(-a)/(1 + exp(-a))^2 * sin(φ/2)^2)`. -/
private lemma norm_one_add_exp_le (a φ : ℝ) :
    ‖(1 : ℂ) + Complex.exp (-(a : ℂ) + Complex.I * (φ : ℂ))‖ ≤
      (1 + Real.exp (-a)) * Real.exp (-2 * Real.exp (-a) / (1 + Real.exp (-a)) ^ 2 * Real.sin (φ / 2) ^ 2) := by
  have hpos : 0 < 1 + Real.exp (-a) := by linarith [Real.exp_pos (-a)]
  set u := 4 * Real.exp (-a) / (1 + Real.exp (-a)) ^ 2 * Real.sin (φ / 2) ^ 2
  have hsq : ‖(1 : ℂ) + Complex.exp (-(a : ℂ) + Complex.I * (φ : ℂ))‖ ^ 2 ≤
      ((1 + Real.exp (-a)) * Real.exp (-u / 2)) ^ 2 := by
    rw [norm_one_add_exp_sq, mul_pow, ← Real.exp_nat_mul]
    have hcast : ((2 : Nat) : ℝ) * (-u / 2) = -u := by push_cast; ring
    rw [hcast]
    have h1u : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have hident : (1 + Real.exp (-a)) ^ 2 - 4 * Real.exp (-a) * Real.sin (φ / 2) ^ 2 =
        (1 + Real.exp (-a)) ^ 2 * (1 - u) := by
      unfold u; field_simp
    rw [hident]
    exact mul_le_mul_of_nonneg_left h1u (sq_nonneg _)
  have hrew : -u / 2 = -2 * Real.exp (-a) / (1 + Real.exp (-a)) ^ 2 * Real.sin (φ / 2) ^ 2 := by
    unfold u; ring
  rw [← hrew]
  exact le_of_sq_le_sq hsq (mul_nonneg (le_of_lt hpos) (le_of_lt (Real.exp_pos _)))

/-- Dirichlet kernel telescoping identity:
`2 * sin(θ/2) * ∑_{m < M} cos((m + 1) * θ) = sin((M + 1/2) * θ) - sin(θ/2)`. -/
private lemma dirichlet_cos_sum (M : Nat) (θ : ℝ) :
    2 * Real.sin (θ / 2) * ∑ m ∈ range M, Real.cos (((m + 1 : Nat) : ℝ) * θ) =
      Real.sin (((M : ℝ) + 1 / 2) * θ) - Real.sin (θ / 2) := by
  induction M with
  | zero =>
    simp only [range_zero, sum_empty, mul_zero, Nat.cast_zero, zero_add]
    rw [show (1 / 2 : ℝ) * θ = θ / 2 by ring, sub_self]
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hprod : 2 * Real.sin (θ / 2) * Real.cos (((M + 1 : Nat) : ℝ) * θ) =
        Real.sin ((((M + 1 : Nat) : ℝ) + 1 / 2) * θ) - Real.sin (((M : ℝ) + 1 / 2) * θ) := by
      have h1 := Real.sin_add (((M + 1 : Nat) : ℝ) * θ) (θ / 2)
      have h2 := Real.sin_sub (((M + 1 : Nat) : ℝ) * θ) (θ / 2)
      have ha : ((M + 1 : Nat) : ℝ) * θ + θ / 2 = (((M + 1 : Nat) : ℝ) + 1 / 2) * θ := by ring
      have hb : ((M + 1 : Nat) : ℝ) * θ - θ / 2 = ((M : ℝ) + 1 / 2) * θ := by push_cast; ring
      rw [ha] at h1
      rw [hb] at h2
      rw [h1, h2]
      ring
    linarith

/-- Lower bound on `∑_{m < M} sin((m + 1) * θ / 2)^2` for `M ≥ 8` and `|θ| ≤ π`. -/
private lemma sum_sin_sq_lower (M : Nat) (hM : 8 ≤ M) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    min ((M : ℝ) ^ 3 * θ ^ 2 / 40) ((M : ℝ) / 4000) ≤
      ∑ m ∈ range M, Real.sin (((m + 1 : Nat) : ℝ) * θ / 2) ^ 2 := by
  -- Helper: when N * |θ| ≤ π, ∑_{m < N} sin((m+1)*θ/2)^2 ≥ N^3 * θ^2 / 40
  have hsmall : ∀ N : Nat, (N : ℝ) * |θ| ≤ Real.pi →
      (N : ℝ) ^ 3 * θ ^ 2 / 40 ≤ ∑ m ∈ range N, Real.sin (((m + 1 : Nat) : ℝ) * θ / 2) ^ 2 := by
    intro N hN
    have hterm : ∀ m ∈ range N,
        ((m + 1 : Nat) : ℝ) ^ 2 * θ ^ 2 / 10 ≤ Real.sin (((m + 1 : Nat) : ℝ) * θ / 2) ^ 2 := by
      intro m hm
      rw [Finset.mem_range] at hm
      set α := ((m + 1 : Nat) : ℝ) * |θ| / 2
      have hα0 : 0 ≤ α := by positivity
      have hmN : ((m + 1 : Nat) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show m + 1 ≤ N by omega)
      have hα_le : α ≤ Real.pi / 2 := by
        unfold α
        have : ((m + 1 : Nat) : ℝ) * |θ| ≤ (N : ℝ) * |θ| :=
          mul_le_mul_of_nonneg_right hmN (abs_nonneg θ)
        linarith
      have hjordan := Real.mul_le_sin hα0 hα_le
      have hsq_eq : Real.sin (((m + 1 : Nat) : ℝ) * θ / 2) ^ 2 = Real.sin α ^ 2 := by
        rcases le_or_gt 0 θ with hge | hlt
        · unfold α; rw [abs_of_nonneg hge]
        · unfold α; rw [abs_of_neg hlt]
          have : ((m + 1 : Nat) : ℝ) * (-θ) / 2 = -(((m + 1 : Nat) : ℝ) * θ / 2) := by ring
          rw [this, Real.sin_neg, neg_sq]
      rw [hsq_eq]
      have hpi_sq : Real.pi ^ 2 < 10 := by
        have h1 : Real.pi < 3.15 := Real.pi_lt_d2
        nlinarith [Real.pi_pos]
      have h1 : (2 / Real.pi * α) ^ 2 = ((m + 1 : Nat) : ℝ) ^ 2 * θ ^ 2 / Real.pi ^ 2 := by
        unfold α; field_simp; rw [sq_abs]
      have h2 : (2 / Real.pi * α) ^ 2 ≤ Real.sin α ^ 2 := by
        have hnn : 0 ≤ 2 / Real.pi * α := by positivity
        nlinarith
      have h3 : ((m + 1 : Nat) : ℝ) ^ 2 * θ ^ 2 / 10 ≤ ((m + 1 : Nat) : ℝ) ^ 2 * θ ^ 2 / Real.pi ^ 2 := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) (le_of_lt hpi_sq)
      linarith
    have hsum_sq : (N : ℝ) ^ 3 / 3 ≤ ∑ m ∈ range N, ((m + 1 : Nat) : ℝ) ^ 2 := by
      have hnat : ∀ K : Nat, 2 * K ^ 3 ≤ 6 * ∑ m ∈ range K, (m + 1) ^ 2 := by
        intro K
        induction K with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, mul_add]
          have h1 : 2 * k ^ 3 + 6 * (k + 1) ^ 2 = 2 * (k + 1) ^ 3 + (6 * k + 4) := by ring
          omega
      have hR : (2 : ℝ) * (N : ℝ) ^ 3 ≤ 6 * ∑ m ∈ range N, ((m + 1 : Nat) : ℝ) ^ 2 := by
        exact_mod_cast hnat N
      linarith
    calc (N : ℝ) ^ 3 * θ ^ 2 / 40 ≤ ((N : ℝ) ^ 3 / 3) * (θ ^ 2 / 10) := by
          have : 0 ≤ (N : ℝ) ^ 3 * θ ^ 2 := by positivity
          linarith
      _ ≤ (∑ m ∈ range N, ((m + 1 : Nat) : ℝ) ^ 2) * (θ ^ 2 / 10) :=
          mul_le_mul_of_nonneg_right hsum_sq (by positivity)
      _ = ∑ m ∈ range N, ((m + 1 : Nat) : ℝ) ^ 2 * θ ^ 2 / 10 := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ ∑ m ∈ range N, Real.sin (((m + 1 : Nat) : ℝ) * θ / 2) ^ 2 := Finset.sum_le_sum hterm
  -- Case split on M * |θ|
  by_cases h1 : (M : ℝ) * |θ| ≤ 2
  · apply le_trans (min_le_left _ _)
    exact hsmall M (le_trans h1 (by linarith [Real.pi_gt_three]))
  · push Not at h1
    apply le_trans (min_le_right _ _)
    by_cases h2 : (M : ℝ) * |θ| ≤ 8
    · -- Case 2: 2 < M * |θ| ≤ 8. Take N = M / 3 (so M / 4 ≤ N ≤ M and N * |θ| ≤ 8/3 ≤ π).
      set N := M / 3
      have hNM : N ≤ M := Nat.div_le_self M 3
      have hN_ge : (M : ℝ) / 4 ≤ (N : ℝ) := by
        have hnat : M ≤ 4 * N := by unfold N; omega
        have hR : (M : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hnat
        linarith
      have hN_le : (N : ℝ) ≤ (M : ℝ) / 3 := by
        have hnat : 3 * N ≤ M := Nat.mul_div_le M 3
        have hR : 3 * (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnat
        linarith
      have hNθ : (N : ℝ) * |θ| ≤ Real.pi := by
        have : (N : ℝ) * |θ| ≤ ((M : ℝ) / 3) * |θ| := mul_le_mul_of_nonneg_right hN_le (abs_nonneg θ)
        linarith [Real.pi_gt_three]
      have hsub : ∑ m ∈ range N, Real.sin (((m + 1 : Nat) : ℝ) * θ / 2) ^ 2 ≤
          ∑ m ∈ range M, Real.sin (((m + 1 : Nat) : ℝ) * θ / 2) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) fun _ _ _ => sq_nonneg _
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      have hθ_ge : 2 / (M : ℝ) ≤ |θ| := by rw [div_le_iff₀ hMpos]; linarith
      have hθsq : 4 / (M : ℝ) ^ 2 ≤ θ ^ 2 := by
        rw [← sq_abs θ]
        have h := pow_le_pow_left₀ (by positivity) hθ_ge 2
        calc 4 / (M : ℝ) ^ 2 = (2 / (M : ℝ)) ^ 2 := by rw [div_pow]; norm_num
          _ ≤ |θ| ^ 2 := h
      have hN3 : (M : ℝ) ^ 3 / 64 ≤ (N : ℝ) ^ 3 := by
        have h := pow_le_pow_left₀ (by positivity) hN_ge 3
        calc (M : ℝ) ^ 3 / 64 = ((M : ℝ) / 4) ^ 3 := by ring
          _ ≤ (N : ℝ) ^ 3 := h
      have hprod : (M : ℝ) / 640 ≤ (N : ℝ) ^ 3 * θ ^ 2 / 40 := by
        have hmul : ((M : ℝ) ^ 3 / 64) * (4 / (M : ℝ) ^ 2) ≤ (N : ℝ) ^ 3 * θ ^ 2 :=
          mul_le_mul hN3 hθsq (by positivity) (by positivity)
        have hident : ((M : ℝ) ^ 3 / 64) * (4 / (M : ℝ) ^ 2) = (M : ℝ) / 16 := by
          field_simp; ring
        linarith
      have hsm := hsmall N hNθ
      linarith
    · -- Case 3: 8 < M * |θ|, |θ| ≤ π: use Dirichlet kernel!
      push Not at h2
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      have hθpos : 0 < |θ| := by nlinarith
      have hsin_ge : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
        have hj := Real.mul_le_sin (show 0 ≤ |θ| / 2 by positivity) (by linarith)
        have heq : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
          rcases le_or_gt 0 θ with hge | hlt
          · rw [abs_of_nonneg hge, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonneg hge]))]
          · rw [abs_of_neg hlt]
            have : Real.sin (-θ / 2) = -Real.sin (θ / 2) := by rw [neg_div, Real.sin_neg]
            rw [← abs_neg, ← this, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_neg hlt]))]
        rw [heq]
        have hrew : 2 / Real.pi * (|θ| / 2) = |θ| / Real.pi := by ring
        linarith
      have hsin_pos : 0 < |Real.sin (θ / 2)| := lt_of_lt_of_le (by positivity) hsin_ge
      have hdir := congrArg abs (dirichlet_cos_sum M θ)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hdir
      have hnum_le : |Real.sin (((M : ℝ) + 1 / 2) * θ) - Real.sin (θ / 2)| ≤ 2 := by
        calc |Real.sin (((M : ℝ) + 1 / 2) * θ) - Real.sin (θ / 2)|
            ≤ |Real.sin (((M : ℝ) + 1 / 2) * θ)| + |Real.sin (θ / 2)| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
          _ = 2 := by norm_num
      have hcos_le : |∑ m ∈ range M, Real.cos (((m + 1 : Nat) : ℝ) * θ)| ≤ Real.pi / |θ| := by
        have h1 : 2 * |Real.sin (θ / 2)| * |∑ m ∈ range M, Real.cos (((m + 1 : Nat) : ℝ) * θ)| ≤ 2 := by linarith
        have h2' : |∑ m ∈ range M, Real.cos (((m + 1 : Nat) : ℝ) * θ)| ≤ 1 / |Real.sin (θ / 2)| := by
          rw [le_div_iff₀ hsin_pos]; linarith
        have h3 : 1 / |Real.sin (θ / 2)| ≤ Real.pi / |θ| := by
          rw [div_le_div_iff₀ hsin_pos hθpos, one_mul]
          have : |θ| ≤ Real.pi * |Real.sin (θ / 2)| := by
            have := mul_le_mul_of_nonneg_left hsin_ge (le_of_lt Real.pi_pos)
            rwa [mul_div_cancel₀ _ (ne_of_gt Real.pi_pos)] at this
          linarith
        exact le_trans h2' h3
      have hcos_M : |∑ m ∈ range M, Real.cos (((m + 1 : Nat) : ℝ) * θ)| ≤ (M : ℝ) / 2 := by
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have : Real.pi / |θ| ≤ (M : ℝ) / 2 := by
          rw [div_le_iff₀ hθpos]; nlinarith
        exact le_trans hcos_le this
      have hident : ∑ m ∈ range M, Real.sin (((m + 1 : Nat) : ℝ) * θ / 2) ^ 2 =
          (M : ℝ) / 2 - (1 / 2) * ∑ m ∈ range M, Real.cos (((m + 1 : Nat) : ℝ) * θ) := by
        have hpt : ∀ m, Real.sin (((m + 1 : Nat) : ℝ) * θ / 2) ^ 2 =
            1 / 2 - (1 / 2) * Real.cos (((m + 1 : Nat) : ℝ) * θ) := by
          intro m
          have h := Real.cos_two_mul (((m + 1 : Nat) : ℝ) * θ / 2)
          rw [show 2 * (((m + 1 : Nat) : ℝ) * θ / 2) = ((m + 1 : Nat) : ℝ) * θ by ring] at h
          have hsc := Real.sin_sq_add_cos_sq (((m + 1 : Nat) : ℝ) * θ / 2)
          linarith
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring
      rw [hident]
      have habs := (abs_le.mp hcos_M).2
      linarith

/-- **Elementary minor-arc bound**: for `0 < t ≤ 1/10` and `|θ| ≤ π`,
`‖P_cplx (exp (-t + I * θ))‖ ≤ (P_cplx (exp (-t))).re * exp (-min (θ^2 / t^3) (1 / t) / 20000)`. -/
theorem norm_P_cplx_minor {t θ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 10) (hθ : |θ| ≤ Real.pi) :
    ‖P_cplx (Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)))‖ ≤
      (P_cplx (Complex.exp (-(t : ℂ)))).re * Real.exp (-min (θ ^ 2 / t ^ 3) (1 / t) / 20000) := by
  set M : Nat := Nat.floor (1 / t)
  have h1t : 10 ≤ 1 / t := by rw [le_div_iff₀ ht0]; linarith
  have hM_ge8 : 8 ≤ M := by
    have : 10 ≤ M := Nat.le_floor h1t
    omega
  have hM_ge : 1 / (2 * t) ≤ (M : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (1 / t)
    have hM_real : (1 / t) - 1 ≤ (M : ℝ) := le_of_lt hfl
    have : 1 ≤ 1 / (2 * t) := by rw [le_div_iff₀ (by linarith)]; linarith
    have : 1 / t - 1 / (2 * t) = 1 / (2 * t) := by field_simp; ring
    linarith
  have hM_le : (M : ℝ) ≤ 1 / t := Nat.floor_le (by positivity)
  have hnorm_lt : ‖Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ))‖ < 1 :=
    norm_exp_neg_add_I_lt_one ht0 θ
  have hnorm_ltR : ‖Complex.exp (-(t : ℂ))‖ < 1 :=
    norm_exp_neg_lt_one (by simpa using ht0)
  -- For every N ≥ M, bound ∏_{m < N} ‖1 + exp(-(m+1)(t - I*θ))‖ ≤ (∏_{m < N} (1 + exp(-(m+1)t))) * exp(...)
  have hprod_le : ∀ N : Nat, M ≤ N →
      ‖∏ m ∈ range N, (1 + Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)) ^ (m + 1))‖ ≤
        (∏ m ∈ range N, (1 + Real.exp (-((m + 1 : Nat) : ℝ) * t))) *
          Real.exp (-min (θ ^ 2 / t ^ 3) (1 / t) / 20000) := by
    intro N hMN
    rw [norm_prod]
    have hfac : ∀ m ∈ range N,
        ‖1 + Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)) ^ (m + 1)‖ ≤
          (1 + Real.exp (-((m + 1 : Nat) : ℝ) * t)) *
            Real.exp (-2 * Real.exp (-((m + 1 : Nat) : ℝ) * t) /
              (1 + Real.exp (-((m + 1 : Nat) : ℝ) * t)) ^ 2 * Real.sin (((m + 1 : Nat) : ℝ) * θ / 2) ^ 2) := by
      intro m _
      have hexp : Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)) ^ (m + 1) =
          Complex.exp (-((((m + 1 : Nat) : ℝ) * t : ℝ) : ℂ) + Complex.I * ((((m + 1 : Nat) : ℝ) * θ : ℝ) : ℂ)) := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hexp, neg_mul (((m + 1 : Nat) : ℝ)) t]
      exact norm_one_add_exp_le (((m + 1 : Nat) : ℝ) * t) (((m + 1 : Nat) : ℝ) * θ)
    have hstep1 : ∏ m ∈ range N, ‖1 + Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)) ^ (m + 1)‖ ≤
        (∏ m ∈ range N, (1 + Real.exp (-((m + 1 : Nat) : ℝ) * t))) *
          Real.exp (-(∑ m ∈ range N,
            2 * Real.exp (-((m + 1 : Nat) : ℝ) * t) /
              (1 + Real.exp (-((m + 1 : Nat) : ℝ) * t)) ^ 2 * Real.sin (((m + 1 : Nat) : ℝ) * θ / 2) ^ 2)) := by
      calc ∏ m ∈ range N, ‖1 + Complex.exp (-(t : ℂ) + Complex.I * (θ : ℂ)) ^ (m + 1)‖
          ≤ ∏ m ∈ range N, ((1 + Real.exp (-((m + 1 : Nat) : ℝ) * t)) *
              Real.exp (-2 * Real.exp (-((m + 1 : Nat) : ℝ) * t) /
                (1 + Real.exp (-((m + 1 : Nat) : ℝ) * t)) ^ 2 * Real.sin (((m + 1 : Nat) : ℝ) * θ / 2) ^ 2)) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hfac
        _ = (∏ m ∈ range N, (1 + Real.exp (-((m + 1 : Nat) : ℝ) * t))) *
              ∏ m ∈ range N, Real.exp (-2 * Real.exp (-((m + 1 : Nat) : ℝ) * t) /
                (1 + Real.exp (-((m + 1 : Nat) : ℝ) * t)) ^ 2 * Real.sin (((m + 1 : Nat) : ℝ) * θ / 2) ^ 2) :=
            Finset.prod_mul_distrib
        _ = (∏ m ∈ range N, (1 + Real.exp (-((m + 1 : Nat) : ℝ) * t))) *
              Real.exp (-(∑ m ∈ range N,
                2 * Real.exp (-((m + 1 : Nat) : ℝ) * t) /
                  (1 + Real.exp (-((m + 1 : Nat) : ℝ) * t)) ^ 2 * Real.sin (((m + 1 : Nat) : ℝ) * θ / 2) ^ 2)) := by
            congr 1; rw [← Real.exp_sum]; congr 1; rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun m _ => by ring
    refine hstep1.trans ?_
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun m _ => by linarith [Real.exp_pos (-((m + 1 : Nat) : ℝ) * t)])
    apply Real.exp_le_exp.mpr
    rw [show -min (θ ^ 2 / t ^ 3) (1 / t) / 20000 = -(min (θ ^ 2 / t ^ 3) (1 / t) / 20000) by ring]
    apply neg_le_neg
    -- Lower bound the sum over m < N by restricting to m < M, where exp(-(m+1)t) ≥ exp(-1) ≥ 1/3
    have hcoeff_ge : ∀ m ∈ range M,
        (1 / 3 : ℝ) ≤ 2 * Real.exp (-((m + 1 : Nat) : ℝ) * t) /
          (1 + Real.exp (-((m + 1 : Nat) : ℝ) * t)) ^ 2 := by
      intro m hm
      rw [Finset.mem_range] at hm
      have hm1 : ((m + 1 : Nat) : ℝ) * t ≤ 1 := by
        have hmM : ((m + 1 : Nat) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show m + 1 ≤ M by omega)
        have := mul_le_mul_of_nonneg_right (le_trans hmM hM_le) (le_of_lt ht0)
        rwa [one_div_mul_cancel (ne_of_gt ht0)] at this
      set r := Real.exp (-((m + 1 : Nat) : ℝ) * t)
      have hr_le : r ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) (m + 1)])
      have hr_ge : (1 / 3 : ℝ) ≤ r := by
        have he1 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
        have h1 : Real.exp (-1) ≤ r := Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_neg, ← one_div] at h1
        exact le_trans (one_div_le_one_div_of_le (Real.exp_pos 1) he1) h1
      -- Check 1/3 ≤ 2*r / (1 + r)^2 ↔ (1 + r)^2 ≤ 6*r ↔ r^2 - 4*r + 1 ≤ 0, true on [1/3, 1]!
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [sq_nonneg (r - 1)]
    have hsum_ge : (1 / 3 : ℝ) * ∑ m ∈ range M, Real.sin (((m + 1 : Nat) : ℝ) * θ / 2) ^ 2 ≤
        ∑ m ∈ range N, 2 * Real.exp (-((m + 1 : Nat) : ℝ) * t) /
          (1 + Real.exp (-((m + 1 : Nat) : ℝ) * t)) ^ 2 * Real.sin (((m + 1 : Nat) : ℝ) * θ / 2) ^ 2 := by
      calc (1 / 3 : ℝ) * ∑ m ∈ range M, Real.sin (((m + 1 : Nat) : ℝ) * θ / 2) ^ 2
          = ∑ m ∈ range M, (1 / 3 : ℝ) * Real.sin (((m + 1 : Nat) : ℝ) * θ / 2) ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ m ∈ range M, 2 * Real.exp (-((m + 1 : Nat) : ℝ) * t) /
              (1 + Real.exp (-((m + 1 : Nat) : ℝ) * t)) ^ 2 * Real.sin (((m + 1 : Nat) : ℝ) * θ / 2) ^ 2 :=
            Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_right (hcoeff_ge m hm) (sq_nonneg _)
        _ ≤ ∑ m ∈ range N, 2 * Real.exp (-((m + 1 : Nat) : ℝ) * t) /
              (1 + Real.exp (-((m + 1 : Nat) : ℝ) * t)) ^ 2 * Real.sin (((m + 1 : Nat) : ℝ) * θ / 2) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) fun _ _ _ => by positivity
    have htrig := sum_sin_sq_lower M hM_ge8 hθ
    have hM3 : (1 / (8 * t ^ 3)) ≤ (M : ℝ) ^ 3 := by
      have h := pow_le_pow_left₀ (by positivity) hM_ge 3
      calc 1 / (8 * t ^ 3) = (1 / (2 * t)) ^ 3 := by field_simp; ring
        _ ≤ (M : ℝ) ^ 3 := h
    have hmin_ge : min (θ ^ 2 / t ^ 3) (1 / t) / 20000 ≤
        (1 / 3 : ℝ) * min ((M : ℝ) ^ 3 * θ ^ 2 / 40) ((M : ℝ) / 4000) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      apply le_min
      · apply le_trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
        have h1 : θ ^ 2 / (8 * t ^ 3) ≤ (M : ℝ) ^ 3 * θ ^ 2 := by
          have := mul_le_mul_of_nonneg_right hM3 (sq_nonneg θ)
          calc θ ^ 2 / (8 * t ^ 3) = (1 / (8 * t ^ 3)) * θ ^ 2 := by ring
            _ ≤ (M : ℝ) ^ 3 * θ ^ 2 := this
        have h2 : (0 : ℝ) ≤ θ ^ 2 / t ^ 3 := by positivity
        linarith [show θ ^ 2 / (8 * t ^ 3) = (1 / 8) * (θ ^ 2 / t ^ 3) by field_simp]
      · apply le_trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
        have hM_ge9 : (9 / 10 : ℝ) * (1 / t) ≤ (M : ℝ) := by
          have hfl := Nat.sub_one_lt_floor (1 / t)
          have hM_real : (1 / t) - 1 ≤ (M : ℝ) := le_of_lt hfl
          linarith
        have h2 : (0 : ℝ) ≤ 1 / t := by positivity
        linarith
    linarith
  -- Pass to limit N → ∞!
  have hlimL := (tendsto_euler_prod_P_cplx hnorm_lt).norm
  have hlimR : Tendsto (fun N : Nat => (∏ m ∈ range N, (1 + Real.exp (-((m + 1 : Nat) : ℝ) * t))) *
      Real.exp (-min (θ ^ 2 / t ^ 3) (1 / t) / 20000)) atTop
      (nhds ((P_cplx (Complex.exp (-(t : ℂ)))).re * Real.exp (-min (θ ^ 2 / t ^ 3) (1 / t) / 20000))) := by
    apply Tendsto.mul_const
    have hre := (Complex.reCLM.continuous.tendsto _).comp (tendsto_euler_prod_P_cplx hnorm_ltR)
    simp only [Function.comp_def, Complex.reCLM_apply] at hre
    refine hre.congr fun N => ?_
    have hcast : (∏ m ∈ range N, (1 + Complex.exp (-(t : ℂ)) ^ (m + 1))) =
        (((∏ m ∈ range N, (1 + Real.exp (-((m + 1 : Nat) : ℝ) * t)) : ℝ) : ℂ)) := by
      push_cast
      refine Finset.prod_congr rfl fun m _ => ?_
      congr 1
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hcast, Complex.ofReal_re]
  exact le_of_tendsto_of_tendsto hlimL hlimR (Filter.eventually_atTop.mpr ⟨M, hprod_le⟩)

/-- Upper bound on the real generating function `(P_cplx (exp (-t))).re ≤ exp (π^2/(12t) - log 2/2 + t)`. -/
theorem P_cplx_real_le_exp {t : ℝ} (ht : 0 < t) :
    (P_cplx (Complex.exp (-(t : ℂ)))).re ≤ Real.exp (Real.pi ^ 2 / (12 * t) - Real.log 2 / 2 + t) := by
  have hzre : 0 < ((t : ℂ)).re := by simpa using ht
  have hzim : |((t : ℂ)).im| ≤ ((t : ℂ)).re := by simpa using le_of_lt ht
  have hlog := norm_logP_asymp hzre hzim
  have hexp := exp_logP_eq_P_cplx hzre
  have hre_le : (P_cplx (Complex.exp (-(t : ℂ)))).re ≤ Real.exp (logP (t : ℂ)).re := by
    calc (P_cplx (Complex.exp (-(t : ℂ)))).re
        ≤ ‖P_cplx (Complex.exp (-(t : ℂ)))‖ := Complex.re_le_norm _
      _ = ‖Complex.exp (logP (t : ℂ))‖ := by rw [hexp]
      _ = Real.exp (logP (t : ℂ)).re := Complex.norm_exp _
  apply le_trans hre_le
  apply Real.exp_le_exp.mpr
  have hre_diff : (logP (t : ℂ) - ((Real.pi : ℂ) ^ 2 / (12 * (t : ℂ)) - ((Real.log 2 : ℝ) : ℂ) / 2)).re =
      (logP (t : ℂ)).re - (Real.pi ^ 2 / (12 * t) - Real.log 2 / 2) := by
    have hcast : ((Real.pi : ℂ) ^ 2 / (12 * (t : ℂ)) - ((Real.log 2 : ℝ) : ℂ) / 2) =
        (((Real.pi ^ 2 / (12 * t) - Real.log 2 / 2 : ℝ) : ℂ)) := by push_cast; rfl
    rw [hcast, Complex.sub_re, Complex.ofReal_re]
  have hle := le_trans (Complex.re_le_norm _) hlog
  rw [hre_diff, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht)] at hle
  linarith

end OddPartHooksQuZangConjectureFails.CompCAsympGF

