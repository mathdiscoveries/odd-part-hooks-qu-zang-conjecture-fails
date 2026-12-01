/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.SpecDefsConv
public import OddPartHooksQuZangConjectureFails.Series
public import OddPartHooksQuZangConjectureFails.CompBList
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# The majorant convolution of Theorem `thm:compC-finite` (`CompCConv`)

Pure-kernel proof that the majorant hypothesis `2k(k + 1) D(k, n) ≤ C q(n) − Q_1(n)` of
`Spec.compC_tail_neg` follows from coefficientwise nonnegativity of the certified series
`G = T V_k` on `0 ≤ m ≤ n`, through the convolution `(P/T) G = P V_k`:

- the frozen `Spec` definitions (`b`, `qodd`, `conv`, `divX`, `boxGen`, `boxCount`,
  `ratioNum`, `ratio`, `wArr`, `qBig`) are bridged to the library power series of
  `Series.lean` (`b`, `oddPartsFPS`, `mulFPS`, `div1Minus`, `boxFPS`, `bNumTerm`,
  `bRatioFPS`, `partFPS`);
- `b(H, n) = Σ_i q(i) R_H(n − i)` is then the marked-row identity `Series.bFPS_eq`;
- `P = (P/T) T` follows from removing the parts `1, 3, 5, 7, 9` (`partFPS_remove_list`);
- associativity of the convolution and linearity in `V_k` give
  `Σ_i q_{≥11}(i) G(n − i) = C q(n) − Q_1(n) − 2k(k + 1) D(k, n)`, a sum of nonnegative terms.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace OddPartHooksQuZangConjectureFails.CompCConv

open OddPartHooksQuZangConjectureFails.Series

/-! ## Bridges from the frozen `Spec` definitions to the library twins -/

theorem gen_eq : ∀ f n m, Spec.gen f n m = OddPartHooksQuZangConjectureFails.gen f n m
  | f, 0, _ => by cases f <;> rfl
  | 0, _ + 1, _ => rfl
  | f + 1, n + 1, m => by
    unfold Spec.gen OddPartHooksQuZangConjectureFails.gen
    congr 1
    funext a
    rw [gen_eq f (n + 1 - a) a]

theorem oddParts_eq (n : Nat) :
    Spec.oddParts n = OddPartHooksQuZangConjectureFails.oddParts n :=
  gen_eq n n n

theorem b_eq (k n : Nat) : Spec.b k n = OddPartHooksQuZangConjectureFails.b k n := by
  unfold Spec.b OddPartHooksQuZangConjectureFails.b
  rw [oddParts_eq]
  rfl

theorem qodd_eq_FPS (n : Nat) : (Spec.qodd n : Int) = oddPartsFPS n := by
  rw [oddPartsFPS_eq]
  unfold Spec.qodd
  rw [oddParts_eq]

theorem qodd_fun : (fun m => (Spec.qodd m : Int)) = oddPartsFPS :=
  funext qodd_eq_FPS

theorem partsGen_eq :
    ∀ f n m, Spec.partsGen f n m = OddPartHooksQuZangConjectureFails.partsGen f n m
  | f, 0, _ => by cases f <;> rfl
  | 0, _ + 1, _ => rfl
  | f + 1, n + 1, m => by
    unfold Spec.partsGen OddPartHooksQuZangConjectureFails.partsGen
    congr 1
    funext a
    rw [partsGen_eq f (n + 1 - a) a]

theorem allParts_eq (s : Nat) :
    Spec.allParts s = OddPartHooksQuZangConjectureFails.allParts s :=
  partsGen_eq s s s

/-- `conv` is `mulFPS`. -/
theorem conv_eq_mulFPS (f g : Nat → Int) (n : Nat) : Spec.conv f g n = mulFPS f g n := by
  simp only [Spec.conv, mulFPS, sum_range_eq_list_sum]

/-- The in-place pass recursion of `divX`. -/
theorem divX_rec (a : Nat) (ha : 1 ≤ a) (f : Nat → Int) (n : Nat) :
    Spec.divX a f n = f n + if a ≤ n then Spec.divX a f (n - a) else 0 := by
  unfold Spec.divX
  split_ifs with han
  · rw [Nat.div_eq_sub_div (by omega) han, List.range_succ_eq_map, List.map_cons,
      List.sum_cons, List.map_map]
    congr 1
    · simp
    · congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp, Nat.succ_mul]
      congr 1
      generalize j * a = t
      omega
  · rw [Nat.div_eq_of_lt (by omega)]
    simp

/-- `divX a` is `div1Minus a` for `a ≥ 1`. -/
theorem divX_eq_div1Minus (a : Nat) (ha : 1 ≤ a) (f : Nat → Int) :
    Spec.divX a f = div1Minus a f := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [divX_rec a ha f n, div1Minus_eq_rec ha f n]
    split_ifs with h
    · rw [ih (n - a) (by omega)]
    · rfl

theorem divX_two_mul (x r : Nat) :
    Spec.divX (2 * (x + 1 + r)) = div1Minus (2 * (x + 1 + r)) :=
  funext fun f => divX_eq_div1Minus _ (by omega) f

theorem boxGen_eq : ∀ h d n, Spec.boxGen h d n = Series.boxGen h d n
  | 0, _, _ => by unfold Spec.boxGen Series.boxGen; rfl
  | h + 1, d, n => by
    unfold Spec.boxGen Series.boxGen
    congr 1
    funext a
    rw [boxGen_eq h a (n - a)]

theorem boxCount_eq (h d : Nat) : Spec.boxCount h d = boxFPS h d := by
  funext n
  simp only [Spec.boxCount, boxFPS, boxGen_eq]

theorem neg_one_pow_eq_ite (r : Nat) : (-1 : Int) ^ r = if r % 2 = 0 then 1 else -1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one r with h | h
    · have h' : (r + 1) % 2 = 1 := by omega
      simp [h, h']
    · have h' : (r + 1) % 2 = 0 := by omega
      simp [h, h']

/-- The numerator `ratioNum H A r` is `bNumTerm H A r`. -/
theorem ratioNum_eq (H A r : Nat) : Spec.ratioNum H A r = bNumTerm H A r := by
  funext n
  unfold Spec.ratioNum bNumTerm
  simp only [scaleFPS, shiftFPS, subQ2, boxCount_eq, conv_eq_mulFPS, neg_one_pow_eq_ite]
  generalize 2 * (A / 2) + r * (r - 1) + (if A % 2 = 0 then 1 else 3) * (H - 1 - A + 1 + r) = s
  by_cases hs : s ≤ n <;> by_cases he : (n - s) % 2 = 0 <;> simp [hs, he]

/-- The marked-row ratio `ratio H` is `bRatioFPS H`. -/
theorem ratio_eq (H : Nat) : Spec.ratio H = bRatioFPS H := by
  funext n
  simp only [Spec.ratio, bRatioFPS, sum_range_eq_list_sum, ratioNum_eq, divX_two_mul]

/-! ## `b(H, n) = Σ_i q(i) R_H(n − i)` -/

theorem b_eq_conv_ratio (H n : Nat) (hH : 1 ≤ H) :
    (Spec.b H n : Int) = Spec.conv (fun m => (Spec.qodd m : Int)) (Spec.ratio H) n := by
  rw [b_eq, bFPS_eq hH n, conv_eq_mulFPS, ratio_eq, qodd_fun]

/-! ## `q = q_{≥11} * T` -/

theorem qBig_eq (n : Nat) : (Spec.qBig n : Int) = partFPS (oddGeB 11) n := by
  unfold Spec.qBig partFPS
  rw [allParts_eq]
  congr 1
  apply Core.nodup_length_eq_of_mem_iff ((CompB.nodup_allParts n).filter _)
    (nodup_partsList _ _ _ _)
  intro l
  rw [List.mem_filter, CompB.mem_allParts, mem_partsList_top, List.all_eq_true]
  constructor
  · rintro ⟨⟨hpw, hpos, hsum⟩, hall⟩
    exact ⟨hpw, fun a ha => ⟨hpos a ha, hall a ha⟩, hsum⟩
  · rintro ⟨hpw, hall, hsum⟩
    exact ⟨⟨hpw, fun a ha => (hall a ha).1, hsum⟩, fun a ha => (hall a ha).2⟩

theorem qBig_fun : (fun m => (Spec.qBig m : Int)) = partFPS (oddGeB 11) :=
  funext qBig_eq

theorem tFive_eq :
    Spec.tFive = div1Minus 9 (div1Minus 7 (div1Minus 5 (div1Minus 3 (div1Minus 1 oneFPS)))) := by
  have h5 : Spec.wArr 5 = div1Minus 9 (Spec.wArr 4) := divX_eq_div1Minus 9 (by omega) _
  have h4 : Spec.wArr 4 = div1Minus 7 (Spec.wArr 3) := divX_eq_div1Minus 7 (by omega) _
  have h3 : Spec.wArr 3 = div1Minus 5 (Spec.wArr 2) := divX_eq_div1Minus 5 (by omega) _
  have h2 : Spec.wArr 2 = div1Minus 3 (Spec.wArr 1) := divX_eq_div1Minus 3 (by omega) _
  have h1 : Spec.wArr 1 = div1Minus 1 (Spec.wArr 0) := divX_eq_div1Minus 1 (by omega) _
  have h0 : Spec.wArr 0 = oneFPS := rfl
  show Spec.wArr 5 = _
  rw [h5, h4, h3, h2, h1, h0]

theorem isOdd_remove_eq (x : Nat) :
    (isOddB x && !decide (x ∈ [1, 3, 5, 7, 9])) = oddGeB 11 x := by
  rcases Nat.lt_or_ge x 11 with h | h
  · interval_cases x <;> rfl
  · have hm : decide (x ∈ [1, 3, 5, 7, 9]) = false := by simp; omega
    have hd : decide (11 ≤ x) = true := by simp; omega
    simp only [isOddB, oddGeB, hm, hd, Bool.not_false, Bool.and_true]

theorem oddPartsFPS_eq_mul : oddPartsFPS = mulFPS (partFPS (oddGeB 11)) Spec.tFive := by
  rw [tFive_eq, ← div1Minus_mulFPS_right, ← div1Minus_mulFPS_right, ← div1Minus_mulFPS_right,
    ← div1Minus_mulFPS_right, ← div1Minus_mulFPS_right, mulFPS_one_right]
  unfold oddPartsFPS
  rw [partFPS_remove_list [1, 3, 5, 7, 9] (by decide) (by decide)]
  simp only [List.foldr_cons, List.foldr_nil]
  rw [partFPS_congr isOdd_remove_eq]
  rw [div1Minus_comm 7 9, div1Minus_comm 5 9, div1Minus_comm 3 9, div1Minus_comm 1 9,
    div1Minus_comm 5 7, div1Minus_comm 3 7, div1Minus_comm 1 7, div1Minus_comm 3 5,
    div1Minus_comm 1 5, div1Minus_comm 1 3]

theorem qodd_eq_conv_qBig (n : Nat) :
    (Spec.qodd n : Int) = Spec.conv (fun m => (Spec.qBig m : Int)) Spec.tFive n := by
  rw [qodd_eq_FPS, conv_eq_mulFPS, qBig_fun, ← oddPartsFPS_eq_mul]

/-! ## The convolution `(P/T) G = P V_k` -/

theorem Qsum_eq (n : Nat) :
    (Spec.Qsum n : Int) = ∑ i ∈ Finset.range (n + 1), (Spec.qodd i : Int) := by
  unfold Spec.Qsum
  rw [← sum_range_eq_list_sum, Nat.cast_sum]

theorem Gmaj_eq (k C : Nat) : Spec.Gmaj k C = mulFPS Spec.tFive (Spec.Vmaj k C) :=
  funext fun m => conv_eq_mulFPS _ _ m

theorem conv_qBig_Gmaj (k C n : Nat) (hk : 1 ≤ k) :
    Spec.conv (fun m => (Spec.qBig m : Int)) (Spec.Gmaj k C) n =
      (C : Int) * (Spec.qodd n : Int) - (Spec.Qsum n : Int) -
        2 * (k : Int) * ((k : Int) + 1) * ((Spec.b k n : Int) - (Spec.b (k + 1) n : Int)) := by
  rw [b_eq_conv_ratio k n hk, b_eq_conv_ratio (k + 1) n (by omega), Qsum_eq,
    conv_eq_mulFPS, conv_eq_mulFPS, conv_eq_mulFPS, Gmaj_eq, qBig_fun, ← mulFPS_assoc,
    ← oddPartsFPS_eq_mul, qodd_fun, qodd_eq_FPS]
  unfold mulFPS
  have hsplit : ∀ i ∈ Finset.range (n + 1),
      oddPartsFPS i * Spec.Vmaj k C (n - i) =
        oddPartsFPS i * (if n - i = 0 then (C : Int) else 0) - oddPartsFPS i -
          2 * (k : Int) * ((k : Int) + 1) *
            (oddPartsFPS i * Spec.ratio k (n - i) - oddPartsFPS i * Spec.ratio (k + 1) (n - i)) := by
    intro i _
    unfold Spec.Vmaj
    ring
  have hC : ∑ i ∈ Finset.range (n + 1), oddPartsFPS i * (if n - i = 0 then (C : Int) else 0) =
      (C : Int) * oddPartsFPS n := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp only [Nat.sub_self, ite_true]
      ring
    · intro i hi
      rw [Finset.mem_range] at hi
      simp [show n - i ≠ 0 by omega]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, hC]

theorem compC_maj_of_Gmaj (k C n : Nat) (hk : 1 ≤ k)
    (hG : ∀ m : Nat, m ≤ n → 0 ≤ Spec.Gmaj k C m) :
    2 * (k : Int) * ((k : Int) + 1) * ((Spec.b k n : Int) - (Spec.b (k + 1) n : Int)) ≤
      (C : Int) * (Spec.qodd n : Int) - (Spec.Qsum n : Int) := by
  have h := conv_qBig_Gmaj k C n hk
  have hnn : 0 ≤ Spec.conv (fun m => (Spec.qBig m : Int)) (Spec.Gmaj k C) n := by
    unfold Spec.conv
    apply List.sum_nonneg
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (Int.natCast_nonneg _) (hG _ (Nat.sub_le n i))
  linarith

end OddPartHooksQuZangConjectureFails.CompCConv
