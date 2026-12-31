/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails
import Mathlib.Tactic.Linarith

/-!
# Sanity tests for the frozen statements (`Challenge.lean`)

Kernel-checked tests (`decide +kernel`, zero `sorry`, zero `native_decide`):
- Affirmative and negative definition tests for every custom Spec identifier
  (`gen`, `oddParts`, `conj`, `hook`, `cells`, `hooks`, `b`, `Conjecture17`, `cmax`, and the
  Draft 2 companions `partsGen`, `allParts`, `pcount`, `Tcount`, `Fcount`, `Plin`, `oneOddSize`, `Ccount`,
  `Ccol`, `Rrow`, `tauL`, `sigmaL`, `cornerRest`, `rowRest`, `colRest`, `tauSigmaExcess`,
  `tauConv`, `sigmaConv`, and the odd-`k` identifiers `qodd`, `Qsum`, `qWindow`, `bdiff`,
  `bdiffIter`; Part 3: the checker recurrences `conv`, `divX`, `divXNeg`, `unitSer`, `pArr`,
  `altArr`, `oArr`, `lArr`, `doddL`, `cArr`, `wArr`, `invArr`, `sArr`, `rArr`, `img01`,
  `endpointCheck`, the majorant series `boxGen`, `boxCount`, `ratioNum`, `ratio`, `tFive`,
  `qBig`, `Vmaj`, `Gmaj`, the grid `mulOneMinus`, `qpoch`, `gridArm`, `gridRef`, and the
  Laurent and crossing algebra `binom`, `laurentA`, `laurentE`, `laurentF`, `eqDa`, `eqDe`,
  `eqDf`, `Fk`, `y2`, the generic ones over `ℚ`; Part 4: the periodic-residue tail `Gser`,
  `tailGeo`, `tailPoly`, `tailDenoms`, `tailNumAt`, `tailNum`, `tailTermDeg`, `tailNumDeg`,
  `tailComp`, `tailCompSum`, `tailPer`, `tailScale`, `tailDelta`, `tailSlope`, `tailPhi`,
  `tailPhiSum`, `minUpTo`, `tailMin`);
- Planted mutant (hook without `+ 1`) explicitly shown to disagree with `b`;
- Concrete instances of the frozen theorems by direct computation;
- Exact kernel-bound hypothesis-satisfiability witnesses for every theorem with hypotheses.

The endpoint sign `Spec.CompDEndpointAt c` of Theorem `thm:compD` (a condition only for
`1 ≤ c ≤ 663`, proved unconditionally inside the Lean 4 kernel by `CompDEndpoints.lean`) has
affirmative tests at `c = 1, 2, 3, 665` and negative tests (it is not the even-sign mutant at
`c = 1`, and it places no condition on `c ≥ 664`). Every theorem with hypotheses, the six that
take an endpoint sign, log-concavity of `q` below `n` or the majorant at `n` included, has a
kernel witness of its canonical non-vacuity proposition: the endpoint signs at `c = 1, 2`
are decided outright, `c = 665` needs none, log-concavity is decided at `r = 33` (and shown to
fail at `r = 32`), and the majorant and prefix are decided at `(k, n) = (30, 33)`.
The general Part 4 tail theorems are stated for every `u ≥ 1` and every period `h ≥ 1` divisible by
`1, 3, …, 2u − 1`; the certificate is `(u, h) = (5, 315)` (where `Gser 5 = Gmaj`), whose structural
hypotheses are decided here, while the residue checks themselves are large external evaluations.
The three theorems that assume the residue checks have their hypothesis-satisfiability witnesses at
the toy instance `(u, h, k, C, B) = (1, 1, 1, 6, 4)`, where the slope vanishes and the lower bound
is `0` (and `−4` at `C = 5`, where `[x^5] G_1 = −1`).

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.Sanity

open OddPartHooksQuZangConjectureFails.Spec

/-! ## Affirmative and negative definition tests -/

theorem gen_pos : Spec.gen 3 3 3 = [[1, 1, 1], [3]] := by decide +kernel
theorem gen_neg : Spec.gen 3 3 1 ≠ [[1, 1, 1], [3]] := by decide +kernel

theorem oddParts_length :
    (List.range 14).map (fun n => (Spec.oddParts n).length) =
      [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18] := by
  decide +kernel

theorem oddParts_five : Spec.oddParts 5 = [[1, 1, 1, 1, 1], [3, 1, 1], [5]] := by
  decide +kernel

theorem oddParts_neg : [4, 1] ∉ Spec.oddParts 5 := by decide +kernel

theorem conj_pos : Spec.conj [5, 3, 1] 2 = 2 := by decide +kernel
theorem conj_neg : Spec.conj [5, 3, 1] 2 ≠ 3 := by decide +kernel

theorem hook_pos : Spec.hook [5, 3, 1] 1 1 = 7 := by decide +kernel
theorem hook_neg : Spec.hook [5, 3, 1] 1 1 ≠ 6 := by decide +kernel

theorem cells_pos : Spec.cells [3, 1] = [(1, 1), (1, 2), (1, 3), (2, 1)] := by decide +kernel
theorem cells_neg : (2, 2) ∉ Spec.cells [3, 1] := by decide +kernel

theorem hooks_pos : Spec.hooks [3, 1] = [4, 2, 1, 1] := by decide +kernel
theorem hooks_neg : 3 ∉ Spec.hooks [3, 1] := by decide +kernel

theorem b_ten_small : (List.range' 10 4).map (Spec.b 10) = [5, 2, 6, 5] := by
  decide +kernel

theorem b_eleven_small : (List.range' 11 3).map (Spec.b 11) = [6, 1, 6] := by
  decide +kernel

theorem b_neg : Spec.b 10 13 ≠ 6 := by decide +kernel

theorem cmax_pos : Spec.cmax 10 = 5 ∧ Spec.cmax 60 = 129 := by decide +kernel
theorem cmax_neg : Spec.cmax 8 ≠ 5 := by decide +kernel

theorem conjecture17_not_vacuous_pos :
    Spec.Conjecture17 → Spec.b 11 13 ≤ Spec.b 10 13 :=
  fun h => h 10 13 (by decide) (by decide) (by decide)

theorem conjecture17_refuted_neg : ¬ Spec.Conjecture17 := by
  intro h
  have h13 : Spec.b 11 13 ≤ Spec.b 10 13 := h 10 13 (by decide) (by decide) (by decide)
  have hval : Spec.b 10 13 = 5 ∧ Spec.b 11 13 = 6 := by decide +kernel
  omega

/-- A planted mutant: the hook without its `+ 1`. -/
def hookMutant (l : List Nat) (i j : Nat) : Nat := (l.getD (i - 1) 0 - j) + (Spec.conj l j - i)

/-- `b` computed with the mutant hook. -/
def bMutant (k n : Nat) : Nat :=
  ((Spec.oddParts n).map (fun l => ((Spec.cells l).map (fun c => hookMutant l c.1 c.2)).count k)).sum

theorem mutant_rejected : bMutant 10 13 ≠ Spec.b 10 13 ∨ bMutant 11 13 ≠ Spec.b 11 13 := by
  decide +kernel

/-! ## Concrete instances, by direct computation -/

theorem witness_instance : Spec.b 10 13 = 5 ∧ Spec.b 11 13 = 6 := by
  decide +kernel

theorem line_instance :
    (List.range' 3 7).all (fun k => Spec.b k (k + 3) == 5 && Spec.b (k + 1) (k + 3) == (k + 3) / 2) := by
  decide +kernel

theorem least_instance :
    [8, 10, 12].all (fun k => (List.range 13).all (fun n => n == k + 1 || Spec.b (k + 1) n ≤ Spec.b k n)) := by
  decide +kernel

theorem k_eight_instance :
    (List.range 16).all (fun n => n == 9 || Spec.b 9 n ≤ Spec.b 8 n) := by
  decide +kernel

theorem k_ten_band_instance :
    (List.range 16).filter (fun n => Spec.b 10 n < Spec.b 11 n) = [11, 13, 15] := by
  decide +kernel

/-! ## Non-vacuity of the hypotheses (exact kernel-bound `∃ ..., True` witnesses) -/

theorem line_nonvacuous :
    ∃ (k : Nat), ∃ (_hk : 3 ≤ k), True :=
  ⟨3, by decide, trivial⟩

theorem fails_at_line_nonvacuous :
    ∃ (k : Nat), ∃ (_he : k % 2 = 0), ∃ (_hk : 10 ≤ k), True :=
  ⟨10, by decide, by decide, trivial⟩

theorem least_failure_nonvacuous :
    ∃ (k : Nat), ∃ (n : Nat), ∃ (_he : k % 2 = 0), ∃ (_hk : 8 ≤ k),
      ∃ (_hn : n ≠ k + 1), ∃ (_hfail : Spec.b k n < Spec.b (k + 1) n), True :=
  ⟨10, 13, by decide, by decide, by decide, by decide +kernel, trivial⟩

theorem k_eight_nonvacuous :
    ∃ (n : Nat), ∃ (_hn : n ≠ 9), True :=
  ⟨10, by decide, trivial⟩

theorem bands_nonvacuous :
    ∃ (k : Nat), ∃ (n : Nat), ∃ (_he : k % 2 = 0), ∃ (_hk₁ : 8 ≤ k),
      ∃ (_hk₂ : k ≤ 60), ∃ (_hn : n ≠ k + 1), True :=
  ⟨10, 13, by decide, by decide, by decide, by decide, trivial⟩

/-! ## Draft 2 companion definitions: affirmative and negative tests -/

theorem partsGen_pos : Spec.partsGen 3 3 2 = [[1, 1, 1], [2, 1]] := by decide +kernel
theorem partsGen_neg : [3] ∉ Spec.partsGen 3 3 2 := by decide +kernel

theorem allParts_pos : Spec.allParts 4 = [[1, 1, 1, 1], [2, 1, 1], [2, 2], [3, 1], [4]] := by
  decide +kernel
theorem allParts_neg : [3, 2] ∉ Spec.allParts 4 := by decide +kernel

theorem pcount_pos : (List.range 10).map Spec.pcount = [1, 1, 2, 3, 5, 7, 11, 15, 22, 30] := by
  decide +kernel
theorem pcount_neg : Spec.pcount 5 ≠ 6 := by decide +kernel

theorem Tcount_pos : (List.range 8).map Spec.Tcount = [0, 1, 3, 6, 12, 20, 35, 54] := by
  decide +kernel
theorem Tcount_neg : Spec.Tcount 4 ≠ 11 := by decide +kernel

theorem Fcount_pos : (List.range 8).map Spec.Fcount = [0, 0, 1, 2, 5, 8, 15, 23] := by
  decide +kernel
theorem Fcount_neg : Spec.Fcount 4 ≠ 4 := by decide +kernel

theorem Plin_pos : (List.range 6).map (fun t => Spec.Plin 7 (2 * t)) = [4, 2, 3, 2, 1, -4] := by
  decide +kernel
theorem Plin_neg : Spec.Plin 6 10 ≠ -6 := by decide +kernel

theorem oneOddSize_pos : Spec.oneOddSize [3, 3, 2] = true := by decide +kernel
theorem oneOddSize_neg : Spec.oneOddSize [3, 1] ≠ true := by decide +kernel
theorem oneOddSize_neg_even : Spec.oneOddSize [2, 2] ≠ true := by decide +kernel

theorem Ccount_pos :
    (List.range 12).map Spec.Ccount = [0, 1, 1, 3, 2, 6, 5, 11, 8, 20, 15, 32] := by
  decide +kernel
theorem Ccount_neg : Spec.Ccount 6 ≠ 6 := by decide +kernel

theorem Ccol_pos : (List.range 10).map Spec.Ccol = (List.range 10).map Spec.Ccount := by
  decide +kernel
theorem Ccol_neg : Spec.Ccol 5 ≠ 5 := by decide +kernel

theorem Rrow_pos :
    (List.range 10).map (Spec.Rrow 0) = [0, 1, 1, 2, 3, 5, 7, 9, 13, 18] ∧
      (List.range 10).map (Spec.Rrow 1) = [0, 0, 1, 2, 3, 4, 6, 10, 12, 16] := by
  decide +kernel
theorem Rrow_neg : Spec.Rrow 0 7 ≠ Spec.Rrow 1 7 := by decide +kernel

theorem tauL_pos : Spec.tauL 12 = 6 ∧ Spec.sigmaL 12 = 28 := by decide +kernel
theorem tauL_neg : Spec.tauL 12 ≠ 5 := by decide +kernel
theorem sigmaL_neg : Spec.sigmaL 12 ≠ 16 := by decide +kernel

theorem cornerRest_pos : Spec.cornerRest [5, 3, 1] = 2 := by decide +kernel
theorem cornerRest_neg : Spec.cornerRest [5, 3, 1] ≠ 3 := by decide +kernel

theorem rowRest_pos : Spec.rowRest [5, 3, 1] 2 = 4 := by decide +kernel
theorem rowRest_neg : Spec.rowRest [5, 3, 1] 2 ≠ 3 := by decide +kernel

theorem colRest_pos : Spec.colRest [5, 3, 1] 2 = 5 := by decide +kernel
theorem colRest_neg : Spec.colRest [5, 3, 1] 2 ≠ 4 := by decide +kernel

theorem tauSigmaExcess_pos : Spec.tauSigmaExcess 5 = 59 := by decide +kernel
theorem tauSigmaExcess_neg : Spec.tauSigmaExcess 5 ≠ 58 := by decide +kernel

theorem tauConv_pos : Spec.tauConv 4 = 12 ∧ Spec.sigmaConv 4 = 20 := by decide +kernel
theorem tauConv_neg : Spec.tauConv 4 ≠ 11 := by decide +kernel
theorem sigmaConv_neg : Spec.sigmaConv 4 ≠ 21 := by decide +kernel

/-! ## Draft 2 theorems: concrete instances, by direct computation -/

theorem fails_at_line_iff_instance :
    (List.range' 3 10).all (fun k => decide (Spec.b k (k + 3) < Spec.b (k + 1) (k + 3)) == decide (9 ≤ k)) := by
  decide +kernel

theorem least_failure_unique_instance :
    (List.range' 8 8).filter (fun k => k % 2 == 0 && k + 1 != 13 && decide (Spec.b k 13 < Spec.b (k + 1) 13))
      = [10] := by
  decide +kernel

theorem tau_sigma_tail_instance :
    (List.range' 64 40).all (fun j => decide (8 * Spec.tauL j ≤ Spec.sigmaL j)) := by
  decide +kernel

theorem tau_sigma_fails_small : ¬ (8 * Spec.tauL 24 ≤ Spec.sigmaL 24) := by decide +kernel

theorem eight_T_le_instance :
    (List.range 10).all (fun s => decide (8 * Spec.Tcount s ≤ (s + 199) * Spec.pcount s)) := by
  decide +kernel

theorem Ccount_odd_le_instance :
    (List.range 5).all (fun s =>
      decide (Spec.Ccount (2 * s + 1) ≤ Spec.pcount s + 2 * Spec.Tcount s)) := by
  decide +kernel

/-! ## Draft 2 theorems: non-vacuity of the hypotheses -/

theorem outside_corner_nonvacuous :
    ∃ (n : Nat), ∃ (l : List Nat), ∃ (_hl : l ∈ Spec.oddParts n), ∃ (_hc : (1, 1) ∈ Spec.cells l), True :=
  ⟨5, [3, 1, 1], by decide +kernel, by decide +kernel, trivial⟩

theorem outside_first_row_nonvacuous :
    ∃ (n : Nat), ∃ (l : List Nat), ∃ (j : Nat), ∃ (_hl : l ∈ Spec.oddParts n),
      ∃ (_hc : (1, j) ∈ Spec.cells l), ∃ (_hj : 2 ≤ j), True :=
  ⟨5, [3, 1, 1], 2, by decide +kernel, by decide +kernel, by decide, trivial⟩

theorem outside_first_col_nonvacuous :
    ∃ (n : Nat), ∃ (l : List Nat), ∃ (i : Nat), ∃ (_hl : l ∈ Spec.oddParts n),
      ∃ (_hc : (i, 1) ∈ Spec.cells l), ∃ (_hi : 2 ≤ i), True :=
  ⟨5, [3, 1, 1], 2, by decide +kernel, by decide +kernel, by decide, trivial⟩

theorem outside_interior_nonvacuous :
    ∃ (n : Nat), ∃ (l : List Nat), ∃ (i : Nat), ∃ (j : Nat), ∃ (_hl : l ∈ Spec.oddParts n),
      ∃ (_hc : (i, j) ∈ Spec.cells l), ∃ (_hi : 2 ≤ i), ∃ (_hj : 2 ≤ j), True :=
  ⟨6, [3, 3], 2, 2, by decide +kernel, by decide +kernel, by decide, by decide, trivial⟩

theorem fails_at_line_iff_nonvacuous :
    ∃ (k : Nat), ∃ (_hk : 3 ≤ k), True :=
  ⟨3, by decide, trivial⟩

theorem least_failure_unique_nonvacuous :
    ∃ (k : Nat), ∃ (_he : k % 2 = 0), ∃ (_hk : 8 ≤ k), ∃ (_hn : 13 ≠ k + 1),
      ∃ (_hfail : Spec.b k 13 < Spec.b (k + 1) 13), True :=
  ⟨10, by decide, by decide, by decide, by decide +kernel, trivial⟩

theorem tau_sigma_tail_nonvacuous :
    ∃ (j : Nat), ∃ (_hj : 64 ≤ j), True :=
  ⟨64, by decide, trivial⟩

theorem pcount_mono_nonvacuous :
    ∃ (s : Nat), ∃ (t : Nat), ∃ (_h : s ≤ t), True :=
  ⟨0, 1, by decide, trivial⟩

theorem five_T_lt_nonvacuous :
    ∃ (s : Nat), ∃ (_hs : 332 ≤ s), True :=
  ⟨332, by decide, trivial⟩

theorem Tcount_eq_sum_tau_nonvacuous : ∃ (_s : Nat), True := ⟨0, trivial⟩

theorem mul_pcount_eq_sum_sigma_nonvacuous : ∃ (_s : Nat), True := ⟨0, trivial⟩

theorem eight_T_le_nonvacuous : ∃ (_s : Nat), True := ⟨0, trivial⟩

theorem Ccount_odd_le_nonvacuous : ∃ (_s : Nat), True := ⟨0, trivial⟩

/-! ## Fixed-complement decomposition: instances and non-vacuity -/

theorem compB_instance :
    (List.range 5).all (fun c => (List.range' (c + 1) 3).all (fun H =>
      (Spec.b H (H + c) : Int) ==
        (if c % 2 = 0 then Spec.Plin H c else 0) + (Spec.Rrow (H % 2) c : Int) +
          (Spec.Ccount c : Int))) := by
  decide +kernel

theorem compB_sharp_instance :
    (List.range' 2 4).all (fun c =>
      (Spec.b (c - 1) (2 * c - 1) : Int) ==
        (if c % 2 = 0 then Spec.Plin (c - 1) c else 0) + (Spec.Rrow ((c - 1) % 2) c : Int) +
          (Spec.Ccount c : Int) + (if c % 2 = 0 then 1 else -1)) := by
  decide +kernel

theorem compB_sharp_neg :
    (Spec.b 3 7 : Int) ≠ (Spec.Plin 3 4) + (Spec.Rrow 1 4 : Int) + (Spec.Ccount 4 : Int) := by
  decide +kernel

theorem Plin_even_nonvacuous : ∃ (H : Nat), ∃ (_c : Nat), ∃ (_hH : H % 2 = 0), True :=
  ⟨0, 0, by decide, trivial⟩

theorem Plin_odd_nonvacuous : ∃ (H : Nat), ∃ (_c : Nat), ∃ (_hH : H % 2 = 1), True :=
  ⟨1, 0, by decide, trivial⟩

theorem Ccol_eq_Ccount_nonvacuous : ∃ (_c : Nat), True := ⟨0, trivial⟩

theorem compB_nonvacuous :
    ∃ (c : Nat), ∃ (H : Nat), ∃ (_hc : c ≤ H), ∃ (_h1 : 1 ≤ H), True :=
  ⟨0, 1, by decide, by decide, trivial⟩

theorem compB_sharp_nonvacuous : ∃ (c : Nat), ∃ (_hc : 2 ≤ c), True := ⟨2, by decide, trivial⟩

theorem compB_odd_parity_nonvacuous :
    ∃ (c : Nat), ∃ (H : Nat), ∃ (_hc : c % 2 = 1), ∃ (_hH : c ≤ H), True :=
  ⟨1, 1, by decide, by decide, trivial⟩

theorem compB_even_affine_nonvacuous :
    ∃ (c : Nat), ∃ (H : Nat), ∃ (_hc : c % 2 = 0), ∃ (_hH : c ≤ H), ∃ (_h1 : 1 ≤ H), True :=
  ⟨0, 1, by decide, by decide, by decide, trivial⟩


/-! ## Near-band parity law (`thm:compD`): instances and non-vacuity -/

theorem Rrow_one_le_zero_instance : Spec.Rrow 1 4 ≤ Spec.Rrow 0 5 := by decide +kernel

theorem Rrow_odd_excess_le_instance :
    Spec.Rrow 0 5 ≤ Spec.Rrow 1 4 + Spec.pcount 2 + Spec.Tcount 2 := by
  decide +kernel

theorem compD_odd_step_instance :
    (Spec.b 5 8 : Int) - (Spec.b 6 8 : Int) =
      (Spec.b 3 6 : Int) - (Spec.b 4 6 : Int) - (Spec.pcount (3 / 2) : Int) := by
  decide +kernel

theorem compD_even_step_instance :
    (Spec.b 4 6 : Int) - (Spec.b 5 6 : Int) =
      (Spec.b 2 4 : Int) - (Spec.b 3 4 : Int) + (Spec.pcount (2 / 2) : Int) := by
  decide +kernel

/-- `CompDEndpointAt 1` is the odd sign `D(20, 21) < 0`. -/
theorem compDEndpointAt_one : Spec.CompDEndpointAt 1 := by
  show Spec.b 20 (20 + 1) < Spec.b 21 (20 + 1)
  decide +kernel

/-- `CompDEndpointAt 3` is the odd sign `D(20, 23) < 0`. -/
theorem compDEndpointAt_three : Spec.CompDEndpointAt 3 := by
  show Spec.b 20 (20 + 3) < Spec.b 21 (20 + 3)
  decide +kernel

/-- `CompDEndpointAt 2` is the even sign `D(2, 4) ≥ 0`. -/
theorem compDEndpointAt_two : Spec.CompDEndpointAt 2 := by
  show Spec.b (2 + 1) (2 + 2) ≤ Spec.b 2 (2 + 2)
  decide +kernel

/-- No condition for `c ≥ 664`, where the endpoint is proved for every `c`. -/
theorem compDEndpointAt_665 : Spec.CompDEndpointAt 665 := by
  show True
  trivial

/-- Negative: at `c = 1` the predicate is the strict odd sign, not the even-sign mutant
`D(20, 21) ≥ 0`. -/
theorem compDEndpointAt_one_not_mutant :
    ¬ (Spec.CompDEndpointAt 1 ↔ Spec.b 21 (20 + 1) ≤ Spec.b 20 (20 + 1)) := by
  intro h
  have h1 := h.mp compDEndpointAt_one
  have h2 : Spec.b 20 (20 + 1) < Spec.b 21 (20 + 1) := compDEndpointAt_one
  omega

/-- Negative: the predicate does not confine `c` to `c ≤ 663`. -/
theorem compDEndpointAt_not_bounded : ¬ ∀ c : Nat, Spec.CompDEndpointAt c → c ≤ 663 :=
  fun h => absurd (h 665 compDEndpointAt_665) (by decide)

/-- `compD_even_of_endpoints` at `k = 20`, `c = 2`. -/
theorem compD_even_of_endpoints_instance : Spec.b (20 + 1) (20 + 2) ≤ Spec.b 20 (20 + 2) := by
  decide +kernel

theorem Rrow_one_le_zero_nonvacuous : ∃ (_c : Nat), True := ⟨0, trivial⟩

theorem Rrow_odd_excess_le_nonvacuous : ∃ (_s : Nat), True := ⟨0, trivial⟩

theorem compD_odd_endpoint_nonvacuous : ∃ (s : Nat), ∃ (_hs : 332 ≤ s), True :=
  ⟨332, by decide, trivial⟩

theorem compD_even_endpoint_nonvacuous : ∃ (s : Nat), ∃ (_hs : 332 ≤ s), True :=
  ⟨332, by decide, trivial⟩

theorem compD_odd_step_nonvacuous :
    ∃ (c : Nat), ∃ (k : Nat), ∃ (_hc : c % 2 = 1), ∃ (_hck : c ≤ k), True :=
  ⟨1, 1, by decide, by decide, trivial⟩

theorem compD_even_step_nonvacuous :
    ∃ (c : Nat), ∃ (k : Nat), ∃ (_hc : c % 2 = 0), ∃ (_hc2 : 2 ≤ c), ∃ (_hck : c ≤ k), True :=
  ⟨2, 2, by decide, by decide, by decide, trivial⟩

/-- `compD_of_endpoints` at `k = 20`, `c = 1`, with the endpoint sign `D(20, 21) < 0`. -/
theorem compD_of_endpoints_nonvacuous :
    ∃ (k : Nat), ∃ (c : Nat), ∃ (_he : k % 2 = 0), ∃ (_hk : 20 ≤ k), ∃ (_hc : 1 ≤ c),
      ∃ (_hck : c ≤ k), ∃ (_hc_end : Spec.CompDEndpointAt c), True :=
  ⟨20, 1, by decide, by decide, by decide, by decide, compDEndpointAt_one, trivial⟩

/-- `compD_even_of_endpoints` at `k = c = 2`, with the endpoint sign `D(2, 4) ≥ 0`. -/
theorem compD_even_of_endpoints_nonvacuous :
    ∃ (k : Nat), ∃ (c : Nat), ∃ (_he : k % 2 = 0), ∃ (_hc : c % 2 = 0), ∃ (_hc2 : 2 ≤ c),
      ∃ (_hck : c ≤ k), ∃ (_hc_end : Spec.CompDEndpointAt c), True :=
  ⟨2, 2, by decide, by decide, by decide, by decide, compDEndpointAt_two, trivial⟩

/-- `compD_diag_of_endpoints` at `m = 332` (`c = 665`), where the endpoint sign is no
condition. -/
theorem compD_diag_of_endpoints_nonvacuous :
    ∃ (m : Nat), ∃ (_hm : 9 ≤ m), ∃ (_hc_end : Spec.CompDEndpointAt (2 * m + 1)), True :=
  ⟨332, by decide, compDEndpointAt_665, trivial⟩

/-! ## Odd-`k` negative sets (`thm:compC-finite`): definition tests and instances -/

theorem qodd_pos_def : Spec.qodd 10 = 10 := by decide +kernel
theorem qodd_neg_def : Spec.qodd 10 ≠ 9 := by decide +kernel

theorem Qsum_pos_def : Spec.Qsum 5 = 10 := by decide +kernel
theorem Qsum_neg_def : Spec.Qsum 5 ≠ 9 := by decide +kernel

theorem qWindow_pos_def : Spec.qWindow 13 2 = 45 := by decide +kernel
theorem qWindow_neg_def : Spec.qWindow 13 2 ≠ Spec.Qsum 13 := by decide +kernel

theorem bdiff_pos_def : Spec.bdiff 2 (fun n => (Spec.qodd n : Int)) 10 = 4 := by decide +kernel
theorem bdiff_below_def : Spec.bdiff 2 (fun n => (Spec.qodd n : Int)) 1 = 1 := by decide +kernel

theorem bdiffIter_pos_def :
    Spec.bdiffIter 1 2 (fun n => ((n * n : Nat) : Int)) 5 = 2 := by decide +kernel
theorem bdiffIter_neg_def :
    Spec.bdiffIter 1 1 (fun n => -(n : Int)) 5 = -1 := by decide +kernel

theorem bdiff_ne_def : Spec.bdiff 2 (fun n => (Spec.qodd n : Int)) 10 ≠ 5 := by decide +kernel
theorem bdiffIter_ne_def :
    Spec.bdiffIter 1 2 (fun n => ((n * n : Nat) : Int)) 5 ≠ 3 := by decide +kernel

/-- Log-concavity holds at `n = 33`: `q(32) q(34) = 199680 ≤ 200704 = q(33)²`. -/
theorem dongJi_instance_33 : Spec.qodd 32 * Spec.qodd 34 ≤ Spec.qodd 33 * Spec.qodd 33 := by
  decide +kernel

/-- and fails at `n = 32`: `q(31) q(33) = 152320 > 152100 = q(32)²`, so `33` is sharp. -/
theorem dongJi_fails_32 : Spec.qodd 31 * Spec.qodd 33 > Spec.qodd 32 * Spec.qodd 32 := by
  decide +kernel

theorem qodd_pos_instance : 0 < Spec.qodd 33 := Spec.qodd_pos 33

/-! ## Odd-`k` negative sets: non-vacuity -/

/-- The ratio floor at `(C, M, J) = (1, 33, 1)`: `q(33) < q(33) + q(32)`. -/
theorem compC_floor_33 : 1 * Spec.qodd 33 < Spec.qWindow 33 1 := by decide +kernel

/-- The majorant at `(k, C, n) = (30, 1, 33)`: `2·30·31·D(30, 33) ≤ q(33) − Q_1(33)`. -/
theorem compC_maj_30_33 :
    2 * ((30 : Nat) : Int) * (((30 : Nat) : Int) + 1) *
        ((Spec.b 30 33 : Int) - (Spec.b (30 + 1) 33 : Int)) ≤
      ((1 : Nat) : Int) * (Spec.qodd 33 : Int) - (Spec.Qsum 33 : Int) := by
  decide +kernel

/-- The exact prefix of `Neg(30)` below `33`: `D(30, m) < 0` for `m < 33` exactly at `m = 31`.
Below `30` both counts vanish; `m = 30, 31, 32` are decided. -/
theorem compC_prefix_30 : ∀ m : Nat, m < 33 →
    (Spec.b 30 m < Spec.b (30 + 1) m ↔
      ((30 + 1 ≤ m ∧ m ≤ 30 + 1 ∧ (m - 30) % 2 = 1) ∨ 33 ≤ m)) := by
  intro m hm
  by_cases h30 : m < 30
  · rw [SpecAux.b_eq_zero_of_lt h30, SpecAux.b_eq_zero_of_lt (by omega : m < 30 + 1)]
    constructor
    · intro h
      omega
    · intro h
      omega
  · obtain rfl | rfl | rfl : m = 30 ∨ m = 31 ∨ m = 32 := by omega
    all_goals decide +kernel

/-- `qodd_ratio_mono` at `(j, m, n) = (1, 33, 34)`: log-concavity is needed only at `r = 33`. -/
theorem qodd_ratio_mono_nonvacuous :
    ∃ (j : Nat), ∃ (m : Nat), ∃ (n : Nat), ∃ (_hjm : j + 32 ≤ m), ∃ (_hmn : m ≤ n),
      ∃ (_hLC : ∀ r : Nat, 33 ≤ r → r < n →
        Spec.qodd (r - 1) * Spec.qodd (r + 1) ≤ Spec.qodd r * Spec.qodd r), True :=
  ⟨1, 33, 34, by decide, by decide, fun r h1 h2 => by
    obtain rfl : r = 33 := by omega
    rw [show (33 : Nat) - 1 = 32 from rfl, show (33 : Nat) + 1 = 34 from rfl]
    exact dongJi_instance_33, trivial⟩

/-- `compC_tail_neg` at `(k, C, M, J, n) = (30, 1, 33, 1, 33)`: no log-concavity is needed at
`n = M = 33`. -/
theorem compC_tail_neg_nonvacuous :
    ∃ (k : Nat), ∃ (C : Nat), ∃ (M : Nat), ∃ (J : Nat), ∃ (n : Nat), ∃ (_hk : 1 ≤ k),
      ∃ (_hJM : J + 32 ≤ M), ∃ (_hMn : M ≤ n),
      ∃ (_hfloor : C * Spec.qodd M < Spec.qWindow M J),
      ∃ (_hLC : ∀ r : Nat, 33 ≤ r → r < n →
        Spec.qodd (r - 1) * Spec.qodd (r + 1) ≤ Spec.qodd r * Spec.qodd r),
      ∃ (_hmaj : 2 * (k : Int) * ((k : Int) + 1) * ((Spec.b k n : Int) - (Spec.b (k + 1) n : Int)) ≤
          (C : Int) * (Spec.qodd n : Int) - (Spec.Qsum n : Int)), True :=
  ⟨30, 1, 33, 1, 33, by decide, by decide, by decide, compC_floor_33,
    fun _ _ h2 => absurd h2 (by omega), compC_maj_30_33, trivial⟩

/-- `compC_neg_set` at `(k, C, M, J, c°, N*, n) = (30, 1, 33, 1, 1, 33, 33)`. -/
theorem compC_neg_set_nonvacuous :
    ∃ (k : Nat), ∃ (C : Nat), ∃ (M : Nat), ∃ (J : Nat), ∃ (c0 : Nat), ∃ (Nstar : Nat),
      ∃ (n : Nat), ∃ (_hk : 1 ≤ k), ∃ (_hJM : J + 32 ≤ M), ∃ (_hNM : Nstar ≤ M),
      ∃ (_hfloor : C * Spec.qodd M < Spec.qWindow M J),
      ∃ (_hLC : ∀ r : Nat, 33 ≤ r → r < n →
        Spec.qodd (r - 1) * Spec.qodd (r + 1) ≤ Spec.qodd r * Spec.qodd r),
      ∃ (_hmaj : M ≤ n →
        2 * (k : Int) * ((k : Int) + 1) * ((Spec.b k n : Int) - (Spec.b (k + 1) n : Int)) ≤
          (C : Int) * (Spec.qodd n : Int) - (Spec.Qsum n : Int)),
      ∃ (_hprefix : ∀ m : Nat, m < M →
        (Spec.b k m < Spec.b (k + 1) m ↔
          ((k + 1 ≤ m ∧ m ≤ k + c0 ∧ (m - k) % 2 = 1) ∨ Nstar ≤ m))), True :=
  ⟨30, 1, 33, 1, 1, 33, 33, by decide, by decide, by decide, compC_floor_33,
    fun _ _ h2 => absurd h2 (by omega), fun _ => compC_maj_30_33, compC_prefix_30, trivial⟩

/-- Every hypothesis of the certificate soundness theorem is met by `a ≡ 1`, `h = r = B = 1`. -/
theorem nonneg_of_bdiff_cert_nonvacuous :
    ∃ (a : Nat → Int), ∃ (h : Nat), ∃ (r : Nat), ∃ (B : Nat), ∃ (_hh : 1 ≤ h), ∃ (_hB : h ≤ B),
      ∃ (_htail : ∀ n : Nat, B ≤ n → 0 ≤ Spec.bdiffIter h r a n),
      ∃ (_hbdry : ∀ t : Nat, 1 ≤ t → t < r → ∀ n : Nat, B - h ≤ n → n < B →
        0 ≤ Spec.bdiffIter h t a n),
      ∃ (_hpre : ∀ n : Nat, n < B → 0 ≤ a n), ∃ (_n : Nat), True :=
  ⟨fun _ => 1, 1, 1, 1, by decide, by decide,
    fun n hn => by simp [Spec.bdiffIter, Spec.bdiff, show 1 ≤ n from hn],
    fun t h1 h2 => absurd h2 (by omega), fun _ _ => by simp, 0, trivial⟩

/-! ## Part 3 definition tests: the endpoint recurrences (`SpecDefsRec`) -/

theorem conv_pos_def :
    Spec.conv (fun n => (n : Int)) (fun n => (n : Int) + 1) 3 = 10 := by decide +kernel
theorem conv_neg_def :
    Spec.conv (fun n => (n : Int)) (fun n => (n : Int) + 1) 3 ≠ 9 := by decide +kernel

theorem divX_pos_def : Spec.divX 2 (fun n => (n : Int)) 5 = 9 := by decide +kernel
theorem divX_neg_def : Spec.divX 2 (fun n => (n : Int)) 5 ≠ 5 := by decide +kernel

theorem divXNeg_pos_def : Spec.divXNeg 2 (fun n => (n : Int)) 5 = 3 := by decide +kernel
theorem divXNeg_neg_def : Spec.divXNeg 2 (fun n => (n : Int)) 5 ≠ 9 := by decide +kernel

theorem unitSer_pos_def : (List.range 4).map Spec.unitSer = [1, 0, 0, 0] := by decide +kernel
theorem unitSer_neg_def : Spec.unitSer 1 ≠ 1 := by decide +kernel

theorem pArr_pos_def :
    (List.range 8).map (Spec.pArr 7) = [1, 1, 2, 3, 5, 7, 11, 15] := by decide +kernel
theorem pArr_neg_def : Spec.pArr 3 4 ≠ 5 := by decide +kernel

theorem altArr_pos_def :
    (List.range 8).map (Spec.altArr 7) = [1, -1, 0, -1, 1, -1, 1, -1] := by decide +kernel
theorem altArr_neg_def : Spec.altArr 7 2 ≠ 1 := by decide +kernel

theorem oArr_pos_def : (List.range 8).map Spec.oArr = [0, 1, 1, 2, 2, 4, 5, 8] := by decide +kernel
theorem oArr_neg_def : Spec.oArr 5 ≠ 3 := by decide +kernel

theorem lArr_pos_def :
    (List.range 8).map Spec.lArr = [0, 1, 3, 6, 12, 20, 35, 54] := by decide +kernel
theorem lArr_neg_def : Spec.lArr 4 ≠ 11 := by decide +kernel

theorem doddL_pos_def :
    (List.range 10).map Spec.doddL = [0, 1, 1, 2, 1, 2, 2, 2, 1, 3] := by decide +kernel
theorem doddL_neg_def : Spec.doddL 9 ≠ 2 := by decide +kernel

theorem cArr_pos_def :
    (List.range 10).map Spec.cArr = [0, 1, 1, 3, 2, 6, 5, 11, 8, 20] := by decide +kernel
theorem cArr_neg_def : Spec.cArr 4 ≠ 3 := by decide +kernel

theorem wArr_pos_def :
    (List.range 10).map (Spec.wArr 5) = [1, 1, 1, 2, 2, 3, 4, 5, 6, 8] := by decide +kernel
theorem wArr_neg_def : Spec.wArr 5 9 ≠ 7 := by decide +kernel

theorem invArr_pos_def :
    (List.range 10).map (Spec.invArr 3) = [1, 0, 1, 0, 2, 0, 3, 0, 4, 0] := by decide +kernel
theorem invArr_neg_def : Spec.invArr 3 4 ≠ 3 := by decide +kernel

theorem sArr_pos_def :
    (List.range 10).map (Spec.sArr 1 0) = [1, 0, 0, 0, 1, 0, 1, 0, 3, 0] := by decide +kernel
theorem sArr_neg_def : Spec.sArr 1 0 8 ≠ 2 := by decide +kernel

theorem rArr_pos_def :
    (List.range 10).map (Spec.rArr 0) = [0, 1, 1, 2, 3, 5, 7, 9, 13, 18] ∧
      (List.range 10).map (Spec.rArr 1) = [0, 0, 1, 2, 3, 4, 6, 10, 12, 16] := by decide +kernel
theorem rArr_neg_def : Spec.rArr 0 5 ≠ Spec.rArr 1 5 := by decide +kernel

theorem img01_pos_def :
    (List.range 8).map (Spec.img01 8) = [4, 2, 5, 5, 9, 11, 16, 20] := by decide +kernel
theorem img01_neg_def : Spec.img01 9 1 ≠ 2 := by decide +kernel

theorem endpointCheck_pos_def :
    Spec.endpointCheck 3 = true ∧ Spec.endpointCheck 4 = true := by decide +kernel
theorem endpointCheck_neg_def : ¬ (Spec.img01 21 2 ≤ Spec.img01 20 3) := by decide +kernel
theorem endpointCheck_ne_def : Spec.endpointCheck 3 ≠ false := by decide +kernel

/-! ## Part 3 definition tests: the majorant convolution and the grid (`SpecDefsConv`) -/

theorem boxGen_pos_def : Spec.boxGen 2 2 2 = [[1, 1], [2, 0]] := by decide +kernel
theorem boxGen_neg_def : [0, 2] ∉ Spec.boxGen 2 2 2 := by decide +kernel

theorem boxCount_pos_def :
    (List.range 6).map (Spec.boxCount 2 2) = [1, 1, 2, 1, 1, 0] := by decide +kernel
theorem boxCount_neg_def : Spec.boxCount 2 2 2 ≠ 1 := by decide +kernel

theorem ratioNum_pos_def :
    (List.range 8).map (Spec.ratioNum 3 2 1) = [0, 0, 0, 0, -1, 0, 0, 0] := by decide +kernel
theorem ratioNum_neg_def : Spec.ratioNum 3 2 1 4 ≠ 1 := by decide +kernel

theorem ratio_pos_def :
    (List.range 12).map (Spec.ratio 3) = [0, 0, 0, 2, -1, 1, 1, 1, -1, 2, 1, 1] := by
  decide +kernel
theorem ratio_neg_def : Spec.ratio 3 3 ≠ 1 := by decide +kernel

theorem tFive_pos_def :
    (List.range 12).map Spec.tFive = [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 11] := by decide +kernel
theorem tFive_neg_def : Spec.tFive 9 ≠ 7 := by decide +kernel

theorem qBig_pos_def : [Spec.qBig 0, Spec.qBig 11, Spec.qBig 12, Spec.qBig 13] = [1, 1, 0, 1] := by
  decide +kernel
theorem qBig_neg_def : Spec.qBig 12 ≠ 1 := by decide +kernel

theorem Vmaj_pos_def : (List.range 4).map (Spec.Vmaj 2 3) = [2, -1, -13, 11] := by decide +kernel
theorem Vmaj_neg_def : Spec.Vmaj 2 3 0 ≠ 3 := by decide +kernel

theorem Gmaj_pos_def : (List.range 3).map (Spec.Gmaj 2 3) = [2, 1, -12] := by decide +kernel
theorem Gmaj_neg_def : Spec.Gmaj 2 3 1 ≠ -1 := by decide +kernel

theorem mulOneMinus_pos_def :
    (List.range 6).map (Spec.mulOneMinus 2 (fun n => (n : Int))) = [0, 1, 2, 2, 2, 2] := by
  decide +kernel
theorem mulOneMinus_neg_def : Spec.mulOneMinus 2 (fun n => (n : Int)) 1 ≠ 0 := by decide +kernel

theorem qpoch_pos_def :
    (List.range 6).map (Spec.qpoch 1 2) = [1, -1, -1, 1, 0, 0] := by decide +kernel
theorem qpoch_neg_def : Spec.qpoch 1 2 3 ≠ -1 := by decide +kernel

theorem gridArm_pos_def :
    (List.range 10).map (Spec.gridArm 1 1) = [0, 0, 0, 1, 0, 0, 1, 0, 0, 1] := by decide +kernel
theorem gridArm_neg_def : Spec.gridArm 1 1 2 ≠ 1 := by decide +kernel

theorem gridRef_pos_def :
    (List.range 10).map (Spec.gridRef 1 1) = [0, 0, 0, 1, 0, 0, 1, 0, 0, 1] := by decide +kernel
theorem gridRef_neg_def : Spec.gridRef 1 1 0 ≠ 1 := by decide +kernel

/-! ## Part 3 definition tests: the Laurent and crossing algebra (`SpecDefsAsymp`) -/

theorem binom_pos_def : (List.range 6).map (Spec.binom 5) = [1, 5, 10, 10, 5, 1] := by
  decide +kernel
theorem binom_neg_def : Spec.binom 5 2 ≠ 5 := by decide +kernel

theorem laurentA_pos_def : Spec.laurentA 4 = 17 / 24 := by decide +kernel
theorem laurentA_neg_def : Spec.laurentA 2 ≠ 1 / 2 := by decide +kernel

theorem laurentE_pos_def : Spec.laurentE 2 = -11 / 8 := by decide +kernel
theorem laurentE_neg_def : Spec.laurentE 2 ≠ -3 / 4 := by decide +kernel

theorem laurentF_pos_def : Spec.laurentF 2 = 23 / 16 := by decide +kernel
theorem laurentF_neg_def : Spec.laurentF 2 ≠ 9 / 8 := by decide +kernel

theorem eqDa_pos_def : Spec.eqDa (-1 : Rat) 3 = -1 / 24 := by decide +kernel
theorem eqDa_neg_def : Spec.eqDa (-1 : Rat) 3 ≠ 1 / 24 := by decide +kernel

theorem eqDe_pos_def : Spec.eqDe (-1 : Rat) 3 = 25 / 48 := by decide +kernel
theorem eqDe_neg_def : Spec.eqDe (-1 : Rat) 3 ≠ 1 / 2 := by decide +kernel

theorem eqDf_pos_def : Spec.eqDf (-1 : Rat) 3 = -239 / 288 := by decide +kernel
theorem eqDf_neg_def : Spec.eqDf (-1 : Rat) 3 ≠ -3 / 4 := by decide +kernel

theorem Fk_pos_def : Spec.Fk (3 : Rat) 0 1 = -5 / 36 := by decide +kernel
theorem Fk_neg_def : Spec.Fk (3 : Rat) 0 1 ≠ 0 := by decide +kernel
/-- An exact root: `F_5(9/10) = 0` at `c = 1/27`. -/
theorem Fk_root_def : Spec.Fk (5 : Rat) (1 / 27) (9 / 10) = 0 := by decide +kernel

theorem y2_pos_def : Spec.y2 (2 : Rat) 0 = 37 / 48 := by decide +kernel
theorem y2_neg_def : Spec.y2 (2 : Rat) 0 ≠ 3 / 4 := by decide +kernel

/-! ## Part 3 non-vacuity: the majorant convolution (`thm:compC-finite`) -/

theorem b_eq_conv_ratio_nonvacuous :
    ∃ (H : Nat), ∃ (_n : Nat), ∃ (_hH : 1 ≤ H), True := ⟨1, 0, by decide +kernel, trivial⟩

theorem qodd_eq_conv_qBig_nonvacuous : ∃ (_n : Nat), True := ⟨0, trivial⟩

theorem conv_qBig_Gmaj_nonvacuous :
    ∃ (k : Nat), ∃ (_C : Nat), ∃ (_n : Nat), ∃ (_hk : 1 ≤ k), True :=
  ⟨1, 0, 0, by decide +kernel, trivial⟩

/-- `compC_maj_of_Gmaj` at `(k, C, n) = (1, 1, 0)`: `G = T V_1` has `[x^0] G = 0 ≥ 0`. -/
theorem compC_maj_of_Gmaj_nonvacuous :
    ∃ (k : Nat), ∃ (C : Nat), ∃ (n : Nat), ∃ (_hk : 1 ≤ k),
      ∃ (_hG : ∀ m : Nat, m ≤ n → 0 ≤ Spec.Gmaj k C m), True :=
  ⟨1, 1, 0, by decide +kernel, fun m hm => by
    obtain rfl : m = 0 := by omega
    decide +kernel, trivial⟩

/-! ## Part 3 non-vacuity: the binomial cancellations and the grid (`thm:compC-asymp`) -/

theorem beta_sum_nonvacuous : ∃ (_h : Nat), ∃ (_d : Nat), True := ⟨0, 0, trivial⟩

theorem alt_binom_pow_nonvacuous :
    ∃ (d : Nat), ∃ (j : Nat), ∃ (_hj : j < d), True := ⟨1, 0, by decide +kernel, trivial⟩

theorem grid_collapse_nonvacuous : ∃ (_l : Nat), ∃ (_d : Nat), ∃ (_n : Nat), True :=
  ⟨0, 0, 0, trivial⟩

theorem beta_sum_instance :
    ((List.range 3).map (fun r => (if r % 2 = 0 then (1 : Rat) else -1) *
      ((Spec.binom (1 + 2) 2 : Nat) : Rat) * ((Spec.binom 2 r : Nat) : Rat) /
        ((1 + 1 + r : Nat) : Rat))).sum = 1 / 4 := by
  decide +kernel

/-! ## Part 3 non-vacuity: the Laurent differences and the crossing algebra -/

theorem laurent_Da_nonvacuous : ∃ (k : Nat), ∃ (_hk : 1 ≤ k), True := ⟨1, by decide +kernel, trivial⟩
theorem laurent_De_nonvacuous : ∃ (k : Nat), ∃ (_hk : 1 ≤ k), True := ⟨1, by decide +kernel, trivial⟩
theorem laurent_Df_nonvacuous : ∃ (k : Nat), ∃ (_hk : 1 ≤ k), True := ⟨1, by decide +kernel, trivial⟩

theorem Fk_quadratic_nonvacuous :
    ∃ (α : Type), ∃ (_i1 : Lean.Grind.Field α), ∃ (_i2 : LE α), ∃ (_i3 : LT α),
      ∃ (_i4 : Std.IsLinearOrder α), ∃ (_i5 : Std.LawfulOrderLT α),
      ∃ (_i6 : Lean.Grind.OrderedRing α), ∃ (k : α), ∃ (_c : α), ∃ (y : α),
      ∃ (_hk : 0 < k), ∃ (_hy : y ≠ 0), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    1, 0, 1, by decide +kernel, by decide +kernel, trivial⟩

theorem Fk_half_pos_nonvacuous :
    ∃ (α : Type), ∃ (_i1 : Lean.Grind.Field α), ∃ (_i2 : LE α), ∃ (_i3 : LT α),
      ∃ (_i4 : Std.IsLinearOrder α), ∃ (_i5 : Std.LawfulOrderLT α),
      ∃ (_i6 : Lean.Grind.OrderedRing α), ∃ (k : α), ∃ (c : α),
      ∃ (_hk : 3 ≤ k), ∃ (_hc0 : 0 ≤ c), ∃ (_hc1 : c ≤ 1), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    3, 0, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

theorem Fk_slope_nonvacuous :
    ∃ (α : Type), ∃ (_i1 : Lean.Grind.Field α), ∃ (_i2 : LE α), ∃ (_i3 : LT α),
      ∃ (_i4 : Std.IsLinearOrder α), ∃ (_i5 : Std.LawfulOrderLT α),
      ∃ (_i6 : Lean.Grind.OrderedRing α), ∃ (k : α), ∃ (_c : α), ∃ (y : α), ∃ (y' : α),
      ∃ (_hk : 4 ≤ k), ∃ (_hy : 1 / 2 ≤ y), ∃ (_hyy : y ≤ y'), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    4, 0, 1, 1, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

theorem Fk_y2_nonvacuous :
    ∃ (α : Type), ∃ (_i1 : Lean.Grind.Field α), ∃ (_i2 : LE α), ∃ (_i3 : LT α),
      ∃ (_i4 : Std.IsLinearOrder α), ∃ (_i5 : Std.LawfulOrderLT α),
      ∃ (_i6 : Lean.Grind.OrderedRing α), ∃ (k : α), ∃ (c : α),
      ∃ (_hk : 2 ≤ k), ∃ (_hc0 : 0 ≤ c), ∃ (_hc1 : c ≤ 1), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    2, 0, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

theorem Fk_y2_small_nonvacuous :
    ∃ (α : Type), ∃ (_i1 : Lean.Grind.Field α), ∃ (_i2 : LE α), ∃ (_i3 : LT α),
      ∃ (_i4 : Std.IsLinearOrder α), ∃ (_i5 : Std.LawfulOrderLT α),
      ∃ (_i6 : Lean.Grind.OrderedRing α), ∃ (k : α), ∃ (c : α),
      ∃ (_hk : 5 ≤ k), ∃ (_hc0 : 0 ≤ c), ∃ (_hc1 : c ≤ 1), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    5, 0, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

/-- `root_near_y2` at the exact root `(k, c, y) = (5, 1/27, 9/10)` over `ℚ`. -/
theorem root_near_y2_nonvacuous :
    ∃ (α : Type), ∃ (_i1 : Lean.Grind.Field α), ∃ (_i2 : LE α), ∃ (_i3 : LT α),
      ∃ (_i4 : Std.IsLinearOrder α), ∃ (_i5 : Std.LawfulOrderLT α),
      ∃ (_i6 : Lean.Grind.OrderedRing α), ∃ (k : α), ∃ (c : α), ∃ (y : α),
      ∃ (_hk : 5 ≤ k), ∃ (_hc0 : 0 ≤ c), ∃ (_hc1 : c ≤ 1), ∃ (_hy : 1 / 2 ≤ y),
      ∃ (_h0 : Spec.Fk k c y = 0), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    5, 1 / 27, 9 / 10, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

theorem nstar_coeff_nonvacuous :
    ∃ (α : Type), ∃ (_i1 : Lean.Grind.Field α), ∃ (_i2 : LE α), ∃ (_i3 : LT α),
      ∃ (_i4 : Std.IsLinearOrder α), ∃ (_i5 : Std.LawfulOrderLT α),
      ∃ (_i6 : Lean.Grind.OrderedRing α), ∃ (k : α), ∃ (_c : α),
      ∃ (_hk : 0 < k), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    1, 0, by decide +kernel, trivial⟩

theorem crossing_main_nonvacuous :
    ∃ (α : Type), ∃ (_i1 : Lean.Grind.Field α), ∃ (_i2 : LE α), ∃ (_i3 : LT α),
      ∃ (_i4 : Std.IsLinearOrder α), ∃ (_i5 : Std.LawfulOrderLT α),
      ∃ (_i6 : Lean.Grind.OrderedRing α), ∃ (k : α), ∃ (_c : α), ∃ (y : α),
      ∃ (_hk : 0 < k), ∃ (_hy : y ≠ 0), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    1, 0, 1, by decide +kernel, by decide +kernel, trivial⟩

/-- The crossing identities hold over `ℚ` at `(k, c, y) = (5, 1/27, 9/10)`: an instance. -/
theorem crossing_main_instance :
    2 * (Spec.eqDa (-1) (5 : Rat) * (5 * (5 + 1) * (9 / 10) + 1 / 2 + 1 / 27) + Spec.eqDe (-1) 5 +
      Spec.eqDf (-1) 5 / (5 * (5 + 1) * (9 / 10))) =
      Spec.Fk 5 (1 / 27) (9 / 10) + 1 / (12 * (5 * (5 + 1)) * (5 * (5 + 1)) * (9 / 10)) := by
  decide +kernel

/-! ## Part 3 non-vacuity and instances: the checker recurrences (`thm:compD`) -/

theorem pArr_eq_nonvacuous : ∃ (m : Nat), ∃ (s : Nat), ∃ (_hs : s ≤ m), True :=
  ⟨0, 0, by decide, trivial⟩
theorem altArr_eq_nonvacuous : ∃ (_s : Nat), True := ⟨0, trivial⟩
theorem oArr_eq_nonvacuous : ∃ (_s : Nat), True := ⟨0, trivial⟩
theorem lArr_eq_nonvacuous : ∃ (_s : Nat), True := ⟨0, trivial⟩
theorem cArr_eq_nonvacuous : ∃ (_c : Nat), True := ⟨0, trivial⟩
theorem rArr_eq_nonvacuous : ∃ (ε : Nat), ∃ (_c : Nat), ∃ (_hε : ε ≤ 1), True :=
  ⟨0, 0, by decide, trivial⟩
theorem img01_eq_nonvacuous : ∃ (H : Nat), ∃ (c : Nat), ∃ (_hH : max c 1 ≤ H), True :=
  ⟨1, 0, by decide, trivial⟩
theorem endpointCheck_iff_nonvacuous : ∃ (_c : Nat), True := ⟨0, trivial⟩
theorem compD_endpoint_le19_nonvacuous : ∃ (c : Nat), ∃ (_hc : c ≤ 19), True :=
  ⟨0, by decide, trivial⟩

/-- `img01_eq` at `(H, c) = (10, 4)`: the checker value is the enumerated hook count. -/
theorem img01_eq_instance : Spec.img01 10 4 = (Spec.b 10 14 : Int) := by decide +kernel

/-! ## Part 4 definition tests: the periodic-residue tail (`SpecDefsTail`) -/

theorem Gser_pos_def :
    (List.range 10).map (Spec.Gser 1 1 6) = [5, 0, 3, 2, 1, 0, 3, 2, 1, 0] := by decide +kernel
theorem Gser_neg_def : Spec.Gser 1 1 5 5 ≠ 0 := by decide +kernel
/-- `Gser 5` is the certified series `Gmaj` of the paper, by definition. -/
theorem Gser_five_def : Spec.Gser 5 2 3 1 = Spec.Gmaj 2 3 1 := by decide +kernel

theorem tailGeo_pos_def :
    (List.range 7).map (Spec.tailGeo 3 6) = [1, 0, 0, 1, 0, 0, 0] := by decide +kernel
theorem tailGeo_neg_def : Spec.tailGeo 3 6 6 ≠ 1 := by decide +kernel

theorem tailPoly_pos_def :
    (List.range 4).map (Spec.tailPoly 5 315) = [1, 1, 1, 2] ∧
      (List.range 6).map (Spec.tailPoly 2 3) = [1, 1, 1, 0, 0, 0] := by decide +kernel
theorem tailPoly_neg_def : Spec.tailPoly 2 3 3 ≠ 1 := by decide +kernel

theorem tailDenoms_pos_def : Spec.tailDenoms 3 = [1, 2, 4, 6, 8] := by decide +kernel
theorem tailDenoms_neg_def : Spec.tailDenoms 3 ≠ [2, 4, 6, 8] := by decide +kernel

theorem tailNumAt_pos_def :
    (List.range 6).map (Spec.tailNumAt 2 2) = [0, 0, 0, 1, 0, 0] ∧
      (List.range 6).map (Spec.tailNumAt 3 4) = [0, 0, 0, 0, -1, 0] := by decide +kernel
theorem tailNumAt_neg_def : Spec.tailNumAt 2 2 2 ≠ 1 := by decide +kernel

theorem tailNum_pos_def :
    (List.range 5).map (Spec.tailNum 1 1) = [-1, 0, 0, 0, 0] ∧
      (List.range 5).map (Spec.tailNum 1 2) = [0, -4, 0, 4, 0] ∧
      (List.range 5).map (Spec.tailNum 1 4) = [0, 0, 4, 0, 0] := by decide +kernel
theorem tailNum_neg_def : Spec.tailNum 1 2 3 ≠ -4 := by decide +kernel

theorem tailTermDeg_pos_def : Spec.tailTermDeg 2 1 0 = 3 := by decide +kernel
theorem tailTermDeg_neg_def : Spec.tailTermDeg 2 1 0 ≠ 1 := by decide +kernel

/-- `tailNumDeg k` for the eight certified `k = 3, 5, …, 17`; with `5 · 315` added it stays below
the tail starts `b = 1890` (`k ≤ 7`) and `b = 2205` (`k ≥ 9`) of the certificate. -/
theorem tailNumDeg_pos_def :
    Spec.tailNumDeg 1 = 3 ∧
      [3, 5, 7, 9, 11, 13, 15, 17].map Spec.tailNumDeg = [9, 18, 29, 43, 60, 79, 101, 126] := by
  decide +kernel
theorem tailNumDeg_neg_def : Spec.tailNumDeg 13 ≠ 78 := by decide +kernel

theorem tailComp_pos_def :
    (List.range 8).map (Spec.tailComp 1 1 1 1) = [-1, -2, -3, -4, -5, -6, -7, -8] ∧
      (List.range 8).map (Spec.tailComp 1 1 1 2) = [0, -4, -4, -4, -4, -4, -4, -4] ∧
      (List.range 8).map (Spec.tailComp 1 1 1 4) = [0, 0, 4, 4, 4, 4, 8, 8] := by decide +kernel
theorem tailComp_neg_def : Spec.tailComp 1 1 1 4 6 ≠ 4 := by decide +kernel

theorem tailCompSum_pos_def :
    (List.range 8).map (Spec.tailCompSum 1 1 1) = [-1, -6, -3, -4, -5, -6, -3, -4] := by
  decide +kernel
theorem tailCompSum_neg_def : Spec.tailCompSum 1 1 1 5 ≠ -5 := by decide +kernel

theorem tailPer_pos_def :
    [1, 2, 4, 6, 26, 36].map (Spec.tailPer 315) = [1, 2, 4, 2, 26, 4] := by decide +kernel
theorem tailPer_neg_def : Spec.tailPer 315 6 ≠ 6 := by decide +kernel

/-- `tailScale 315 k` for the eight certified `k` is the `P_lcm` that the C program
`paper/replay/verify_thm31_certs.c` prints when it is run with `--side-15-17`. -/
theorem tailScale_pos_def :
    Spec.tailScale 1 1 = 4 ∧
      [3, 5, 7, 9, 11, 13, 15, 17].map (Spec.tailScale 315) =
        [8, 8, 16, 16, 176, 2288, 4576, 77792] := by decide +kernel
theorem tailScale_neg_def : Spec.tailScale 315 13 ≠ 4576 := by decide +kernel

theorem tailDelta_pos_def :
    [1, 2, 4].map (fun s => Spec.tailDelta 1 1 1 4 s 0) = [-1, 0, 4] := by decide +kernel
theorem tailDelta_neg_def : Spec.tailDelta 1 1 1 4 4 0 ≠ 0 := by decide +kernel

theorem tailSlope_pos_def : Spec.tailSlope 1 1 1 4 0 = 0 := by decide +kernel
/-- Without the marked-row ratios (`k = 0`) the slope is negative: `V_0 = C − 1/(1 − x)`. -/
theorem tailSlope_neg_def : Spec.tailSlope 1 1 0 4 0 ≠ 0 := by decide +kernel

theorem tailPhi_pos_def :
    (List.range 6).map (Spec.tailPhi 1 1 1 4 4 0) = [16, 12, 24, 20, 16, 12] := by decide +kernel
theorem tailPhi_neg_def : Spec.tailPhi 1 1 1 4 4 0 4 ≠ 32 := by decide +kernel

theorem tailPhiSum_pos_def :
    (List.range 6).map (Spec.tailPhiSum 1 1 1 4 0) = [-20, -24, -12, -16, -20, -24] := by
  decide +kernel
theorem tailPhiSum_neg_def : Spec.tailPhiSum 1 1 1 4 0 4 ≠ -32 := by decide +kernel

theorem minUpTo_pos_def :
    Spec.minUpTo (fun j => (7 : Int) - j) 4 = 4 ∧ Spec.minUpTo (fun j => (7 : Int) - j) 0 = 7 := by
  decide +kernel
theorem minUpTo_neg_def : Spec.minUpTo (fun j => (7 : Int) - j) 4 ≠ 7 := by decide +kernel

/-- At the toy instance `(u, h, k, B) = (1, 1, 1, 4)` the lower bound at the only residue is `0`
for `C = 6` and `−4` for `C = 5`, where `[x^5] G_1 = −1`. -/
theorem tailMin_pos_def :
    Spec.tailMin 1 1 1 6 4 0 = 0 ∧ Spec.tailMin 1 1 1 7 4 0 = 4 := by decide +kernel
theorem tailMin_neg_def : ¬ (0 ≤ Spec.tailMin 1 1 1 5 4 0) := by decide +kernel

/-! ## Part 4 instances and non-vacuity: the periodic-residue tail (`thm:compC-finite`) -/

/-- `tail_decomp` at `(u, h, k, C, n) = (1, 1, 1, 6, 5)`. -/
theorem tail_decomp_instance :
    Spec.bdiffIter 1 0 (Spec.Gser 1 1 6) 5 =
      6 * Spec.divX 1 (Spec.tailPoly 1 1) 5 + Spec.tailCompSum 1 1 1 5 := by decide +kernel

/-- `tail_residue` at `(u, h, k, C, B, i, j) = (1, 1, 1, 6, 4, 0, 2)`. -/
theorem tail_residue_instance :
    (Spec.tailScale 1 1 : Int) * Spec.bdiffIter 1 0 (Spec.Gser 1 1 6) (4 + 0 + 1 * 2) =
      (Spec.tailScale 1 1 : Int) * 6 * Spec.divX 1 (Spec.tailPoly 1 1) (4 + 0) +
        Spec.tailPhiSum 1 1 1 4 0 2 + 2 * Spec.tailSlope 1 1 1 4 0 := by decide +kernel

/-- The structural hypotheses hold at the certificate's `(u, h) = (5, 315)`: every odd part
`1, 3, …, 9` divides `315`, and `5 · 315 + tailNumDeg 17 ≤ 1890`. -/
theorem tail_cert_shape_instance :
    (∀ t : Nat, t < 5 → 315 % (2 * t + 1) = 0) ∧ 5 * 315 + Spec.tailNumDeg 17 ≤ 1890 := by
  decide +kernel

theorem tail_decomp_nonvacuous :
    ∃ (u : Nat), ∃ (h : Nat), ∃ (_k : Nat), ∃ (_C : Nat), ∃ (_n : Nat), ∃ (_hu : 1 ≤ u),
      ∃ (_hh : 1 ≤ h), ∃ (_hdiv : ∀ t : Nat, t < u → h % (2 * t + 1) = 0), True :=
  ⟨5, 315, 13, 190, 0, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

theorem tail_residue_nonvacuous :
    ∃ (u : Nat), ∃ (h : Nat), ∃ (k : Nat), ∃ (_C : Nat), ∃ (B : Nat), ∃ (_i : Nat), ∃ (_j : Nat),
      ∃ (_hu : 1 ≤ u), ∃ (_hh : 1 ≤ h), ∃ (_hdiv : ∀ t : Nat, t < u → h % (2 * t + 1) = 0),
      ∃ (_hB : u * h + Spec.tailNumDeg k ≤ B), True :=
  ⟨5, 315, 13, 190, 2205, 0, 0, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, trivial⟩

/-- `tail_decomp_Gmaj` at `(k, C, n) = (1, 6, 2)`: both sides computed. -/
theorem tail_decomp_Gmaj_instance :
    Spec.bdiffIter 315 4 (Spec.Gmaj 1 6) 2 =
      6 * Spec.divX 315 (Spec.tailPoly 5 315) 2 + Spec.tailCompSum 5 315 1 2 := by decide +kernel

theorem tail_decomp_Gmaj_nonvacuous : ∃ (_k : Nat), ∃ (_C : Nat), ∃ (_n : Nat), True :=
  ⟨13, 190, 0, trivial⟩

/-- `tail_residue_Gmaj` at `(k, C, B) = (13, 190, 2205)`, the certificate's tail start. -/
theorem tail_residue_Gmaj_nonvacuous :
    ∃ (k : Nat), ∃ (_C : Nat), ∃ (B : Nat), ∃ (_i : Nat), ∃ (_j : Nat),
      ∃ (_hB : 5 * 315 + Spec.tailNumDeg k ≤ B), True :=
  ⟨13, 190, 2205, 0, 0, by decide +kernel, trivial⟩

/-- `htail_of_tail_checks` at `(u, h, k, C, B) = (1, 1, 1, 6, 4)`, `n = 4`: zero slope and the
lower bound `0` at the only residue. -/
theorem htail_of_tail_checks_nonvacuous :
    ∃ (u : Nat), ∃ (h : Nat), ∃ (k : Nat), ∃ (C : Nat), ∃ (B : Nat), ∃ (_hu : 1 ≤ u),
      ∃ (_hh : 1 ≤ h), ∃ (_hdiv : ∀ t : Nat, t < u → h % (2 * t + 1) = 0),
      ∃ (_hB : u * h + Spec.tailNumDeg k ≤ B),
      ∃ (_hslope : ∀ i : Nat, i < h → Spec.tailSlope u h k B i = 0),
      ∃ (_hmin : ∀ i : Nat, i < h → 0 ≤ Spec.tailMin u h k C B i), ∃ (n : Nat),
      ∃ (_hn : B ≤ n), True :=
  ⟨1, 1, 1, 6, 4, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, 4, by decide +kernel, trivial⟩

/-- `Gser_nonneg_of_tail_checks` at `(u, h, k, C, B) = (1, 1, 1, 6, 4)`: no boundary block
(`u − 1 = 0`) and the prefix `[5, 0, 3, 2]`. -/
theorem Gser_nonneg_of_tail_checks_nonvacuous :
    ∃ (u : Nat), ∃ (h : Nat), ∃ (k : Nat), ∃ (C : Nat), ∃ (B : Nat), ∃ (_hu : 1 ≤ u),
      ∃ (_hh : 1 ≤ h), ∃ (_hdiv : ∀ t : Nat, t < u → h % (2 * t + 1) = 0),
      ∃ (_hB : u * h + Spec.tailNumDeg k ≤ B),
      ∃ (_hslope : ∀ i : Nat, i < h → Spec.tailSlope u h k B i = 0),
      ∃ (_hmin : ∀ i : Nat, i < h → 0 ≤ Spec.tailMin u h k C B i),
      ∃ (_hbdry : ∀ t : Nat, 1 ≤ t → t < u - 1 → ∀ m : Nat, B - h ≤ m → m < B →
        0 ≤ Spec.bdiffIter h t (Spec.Gser u k C) m),
      ∃ (_hpre : ∀ m : Nat, m < B → 0 ≤ Spec.Gser u k C m), ∃ (_n : Nat), True :=
  ⟨1, 1, 1, 6, 4, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun t _ h2 => absurd h2 (by omega), by decide +kernel, 0,
    trivial⟩

/-- `compC_maj_of_tail_checks` at `(u, h, k, C, B, n) = (1, 1, 1, 6, 4, 0)`. -/
theorem compC_maj_of_tail_checks_nonvacuous :
    ∃ (u : Nat), ∃ (h : Nat), ∃ (k : Nat), ∃ (C : Nat), ∃ (B : Nat), ∃ (_n : Nat),
      ∃ (_hu : 1 ≤ u), ∃ (_hh : 1 ≤ h), ∃ (_hdiv : ∀ t : Nat, t < u → h % (2 * t + 1) = 0),
      ∃ (_hk : 1 ≤ k), ∃ (_hB : u * h + Spec.tailNumDeg k ≤ B),
      ∃ (_hslope : ∀ i : Nat, i < h → Spec.tailSlope u h k B i = 0),
      ∃ (_hmin : ∀ i : Nat, i < h → 0 ≤ Spec.tailMin u h k C B i),
      ∃ (_hbdry : ∀ t : Nat, 1 ≤ t → t < u - 1 → ∀ m : Nat, B - h ≤ m → m < B →
        0 ≤ Spec.bdiffIter h t (Spec.Gser u k C) m),
      ∃ (_hpre : ∀ m : Nat, m < B → 0 ≤ Spec.Gser u k C m), True :=
  ⟨1, 1, 1, 6, 4, 0, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, fun t _ h2 => absurd h2 (by omega),
    by decide +kernel, trivial⟩

/-! ## Unconditional `thm:compD` and `thm:compC-asymp`: definition tests and non-vacuity -/

theorem crossingY_pos_def : Spec.crossingY 1 0 = 0 := by
  unfold Spec.crossingY
  simp

theorem crossingY_neg_def : Spec.crossingY 1 1 ≠ 0 := by
  unfold Spec.crossingY
  apply ne_of_gt
  have h1 : (0 : ℝ) < ((1 : Nat) : ℝ) := Nat.cast_pos.mpr (by decide)
  have h12 : (0 : ℝ) < (12 : ℝ) := by linarith
  have hpi2 : (0 : ℝ) < Real.pi ^ 2 := pow_pos Real.pi_pos 2
  have hden : (0 : ℝ) < ((1 : Nat) : ℝ) * (((1 : Nat) : ℝ) + 1) :=
    mul_pos h1 (by linarith)
  exact div_pos (Real.sqrt_pos.mpr (div_pos (mul_pos h12 h1) hpi2)) hden

theorem FkReal_pos_def : Spec.FkReal 5 1 < 0 := by
  unfold Spec.FkReal
  have h5 : (0 : ℝ) < ((5 : Nat) : ℝ) := Nat.cast_pos.mpr (by decide)
  have hK : (0 : ℝ) < ((5 : Nat) : ℝ) * (((5 : Nat) : ℝ) + 1) :=
    mul_pos h5 (by linarith)
  have hnum1 : (0 : ℝ) < ((5 : Nat) : ℝ) / 2 + 1 / 6 := by linarith
  have h1 : (0 : ℝ) < (((5 : Nat) : ℝ) / 2 + 1 / 6) / (((5 : Nat) : ℝ) * (((5 : Nat) : ℝ) + 1) * 1) :=
    div_pos hnum1 (by linarith)
  have h2 : (0 : ℝ) < 3 / (Real.pi ^ 2 * (((5 : Nat) : ℝ) * (((5 : Nat) : ℝ) + 1))) :=
    div_pos (by linarith) (mul_pos (pow_pos Real.pi_pos 2) hK)
  linarith

theorem FkReal_neg_def : Spec.FkReal 5 1 ≠ 0 :=
  ne_of_lt FkReal_pos_def

theorem compD_endpoint_nonvacuous : ∃ (_c : Nat), True := ⟨0, trivial⟩

theorem compD_nonvacuous :
    ∃ (k : Nat), ∃ (c : Nat), ∃ (_he : k % 2 = 0), ∃ (_hk : 20 ≤ k), ∃ (_hc : 1 ≤ c),
      ∃ (_hck : c ≤ k), True :=
  ⟨20, 1, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

theorem compD_even_nonvacuous :
    ∃ (k : Nat), ∃ (c : Nat), ∃ (_he : k % 2 = 0), ∃ (_hc : c % 2 = 0), ∃ (_hc2 : 2 ≤ c),
      ∃ (_hck : c ≤ k), True :=
  ⟨2, 2, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

theorem compD_diag_nonvacuous : ∃ (m : Nat), ∃ (_hm : 9 ≤ m), True :=
  ⟨9, by decide +kernel, trivial⟩

theorem FkReal_unique_root_nonvacuous : ∃ (k : Nat), ∃ (_hk : 5 ≤ k), True :=
  ⟨5, by decide +kernel, trivial⟩

end OddPartHooksQuZangConjectureFails.Sanity
