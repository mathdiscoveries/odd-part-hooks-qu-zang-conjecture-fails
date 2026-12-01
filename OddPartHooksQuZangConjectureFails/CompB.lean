/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.CompBFilter
public import OddPartHooksQuZangConjectureFails.CompBConj
public import OddPartHooksQuZangConjectureFails.CompBEuler
import Mathlib.Tactic.Ring

/-!
# The fixed-complement decomposition (Companion B)

For every `c ≥ 0` and `H ≥ max(c, 1)`,
`b(H, H + c) = [c even] Plin(H, c) + R_{H mod 2}(c) + C(c)` (`compB`), with the closed forms of
the corner term `Plin` (`Plin_even`, `Plin_odd`), the sharpness of the threshold at `H = c − 1`
(`compB_sharp`), the consequences for odd and even `c` (`compB_odd_parity`,
`compB_even_affine`) and the identification of the first-column count with OEIS A090868
(`Ccol_eq_Ccount`).

The proof splits the marked cells of `Series.markedDecomp` by position (`CompBDecomp`), checks
realizability (`CompBFilter`), and uses conjugation (`CompBConj`).

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.CompB

open OddPartHooksQuZangConjectureFails
open OddPartHooksQuZangConjectureFails.Core
open OddPartHooksQuZangConjectureFails.Series

/-! ## Stage 1: closed forms of the corner term -/

theorem sum_map_sub_int {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_map_const_int {α : Type} (l : List α) (k : Int) :
    (l.map (fun _ => k)).sum = k * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring

theorem sum_headD_int (s : Nat) :
    ((allParts s).map (fun ν => (ν.headD 0 : Int))).sum = (Tcount s : Int) := by
  rw [← sum_headD_eq_Tcount, cast_sum_map]

theorem Tcount_int (s : Nat) :
    (Tcount s : Int) = ((allParts s).map (fun ν => (ν.length : Int))).sum := by
  unfold Tcount
  rw [cast_sum_map]

theorem Fcount_int (s : Nat) :
    (Fcount s : Int) = ((allParts s).map (fun ν => ((ν.length / 2 : Nat) : Int))).sum := by
  unfold Fcount
  rw [cast_sum_map]

theorem Plin_even (H c : Nat) (hH : H % 2 = 0) :
    Plin H c = (pcount (c / 2) : Int) * ((H / 2 : Nat) : Int) - (Tcount (c / 2) : Int)
      - (Fcount (c / 2) : Int) := by
  have hterm : ∀ ν ∈ allParts (c / 2),
      (fun ν : List Nat => ((H : Int) + 1 - (ν.length : Int) - 2 * (ν.headD 0 : Int)) / 2) ν =
        (fun ν : List Nat => (((H / 2 : Nat) : Int) - (ν.headD 0 : Int)) -
          ((ν.length / 2 : Nat) : Int)) ν := by
    intro ν _
    dsimp only
    omega
  unfold Plin
  rw [List.map_congr_left hterm, sum_map_sub_int, sum_map_sub_int, sum_map_const_int,
    sum_headD_int, ← Fcount_int]
  unfold pcount
  ring

theorem Plin_odd (H c : Nat) (hH : H % 2 = 1) :
    Plin H c = (pcount (c / 2) : Int) * (((H + 1) / 2 : Nat) : Int) - 2 * (Tcount (c / 2) : Int)
      + (Fcount (c / 2) : Int) := by
  have hterm : ∀ ν ∈ allParts (c / 2),
      (fun ν : List Nat => ((H : Int) + 1 - (ν.length : Int) - 2 * (ν.headD 0 : Int)) / 2) ν =
        (fun ν : List Nat => (((((H + 1) / 2 : Nat) : Int) - (ν.headD 0 : Int)) -
          ((ν.length : Int) - ((ν.length / 2 : Nat) : Int)))) ν := by
    intro ν _
    dsimp only
    omega
  unfold Plin
  rw [List.map_congr_left hterm, sum_map_sub_int, sum_map_sub_int, sum_map_sub_int,
    sum_map_const_int, sum_headD_int, ← Tcount_int, ← Fcount_int]
  unfold pcount
  ring

/-- `Plin(H + 2, c) = Plin(H, c) + p(c/2)`. -/
theorem Plin_add_two (H c : Nat) : Plin (H + 2) c = Plin H c + (pcount (c / 2) : Int) := by
  have hterm : ∀ ν ∈ allParts (c / 2),
      (fun ν : List Nat => (((H + 2 : Nat) : Int) + 1 - (ν.length : Int) -
        2 * (ν.headD 0 : Int)) / 2) ν =
        (fun ν : List Nat => ((H : Int) + 1 - (ν.length : Int) - 2 * (ν.headD 0 : Int)) / 2) ν +
          (fun _ : List Nat => (1 : Int)) ν := by
    intro ν _
    dsimp only
    omega
  unfold Plin pcount
  rw [List.map_congr_left hterm, List.sum_map_add, sum_map_const_int]
  ring

/-! ## Stages 2-6 with the first-column count `Ccol` -/

/-- The decomposition with the first-column count written as `Ccol`. -/
theorem compB_Ccol (c H : Nat) (hH : max c 1 ≤ H) :
    (b H (H + c) : Int) =
      (if c % 2 = 0 then Plin H c else 0) + (Rrow (H % 2) c : Int) + (Ccol c : Int) := by
  have h1 : 1 ≤ H := by omega
  have hc : c ≤ H := by omega
  rw [b_decomp h1 (by omega), col_filter_of_le hc, row_filter_of_le h1 (by omega)]
  push_cast
  split_ifs with he
  · rw [corner_eq_Plin hc]
    ring
  · ring

/-- Sharpness with the first-column count written as `Ccol`. -/
theorem compB_sharp_Ccol (c : Nat) (hc : 2 ≤ c) :
    (b (c - 1) (2 * c - 1) : Int) =
      (if c % 2 = 0 then Plin (c - 1) c else 0) + (Rrow ((c - 1) % 2) c : Int) + (Ccol c : Int)
        + (if c % 2 = 0 then 1 else -1) := by
  have hn : 2 * c - 1 = (c - 1) + c := by omega
  rw [hn, b_decomp (H := c - 1) (c := c) (by omega) (by omega),
    row_filter_of_le (by omega) (by omega)]
  push_cast
  rw [col_filter_sharp hc]
  by_cases he : c % 2 = 0
  · have ho : ¬ c % 2 = 1 := by omega
    simp only [eq_true he, eq_false ho, ite_true, ite_false, corner_sharp hc he]
    ring
  · have ho : c % 2 = 1 := by omega
    simp only [eq_false he, eq_true ho, ite_true, ite_false]
    ring

/-! ## The frozen statements -/

/-- The first-column count is OEIS A090868 (Euler's identity, by an explicit bijection). -/
theorem Ccol_eq_Ccount (c : Nat) : Ccol c = Ccount c := Ccol_eq_Ccount_of_bij c

/-- **Fixed-complement decomposition.** For `H ≥ max(c, 1)`,
`b(H, H + c) = [c even] Plin(H, c) + R_{H mod 2}(c) + C(c)`. -/
theorem compB (c H : Nat) (hH : max c 1 ≤ H) :
    (b H (H + c) : Int) =
      (if c % 2 = 0 then Plin H c else 0) + (Rrow (H % 2) c : Int) + (Ccount c : Int) := by
  rw [compB_Ccol c H hH, Ccol_eq_Ccount]

/-- **Sharpness at `H = c − 1`.** The count exceeds the formula by `+1` for even `c` and falls
short by `1` for odd `c`. -/
theorem compB_sharp (c : Nat) (hc : 2 ≤ c) :
    (b (c - 1) (2 * c - 1) : Int) =
      (if c % 2 = 0 then Plin (c - 1) c else 0) + (Rrow ((c - 1) % 2) c : Int) + (Ccount c : Int)
        + (if c % 2 = 0 then 1 else -1) := by
  rw [compB_sharp_Ccol c hc, Ccol_eq_Ccount]

/-- For odd `c`, `b(H, H + c)` depends on `H ≥ c` only through `H mod 2`. -/
theorem compB_odd_parity (c H : Nat) (hc : c % 2 = 1) (hH : c ≤ H) :
    b (H + 2) (H + 2 + c) = b H (H + c) := by
  have h1 := compB c H (by omega)
  have h2 := compB c (H + 2) (by omega)
  rw [show (H + 2) % 2 = H % 2 by omega] at h2
  simp only [eq_false (show ¬ c % 2 = 0 by omega), ite_false] at h1 h2
  omega

/-- For even `c`, `b(H, H + c)` grows by `p(c/2)` per step `H ↦ H + 2`. -/
theorem compB_even_affine (c H : Nat) (hc : c % 2 = 0) (hH : max c 1 ≤ H) :
    (b (H + 2) (H + 2 + c) : Int) = (b H (H + c) : Int) + (pcount (c / 2) : Int) := by
  rw [compB c H hH, compB c (H + 2) (by omega), show (H + 2) % 2 = H % 2 by omega,
    Plin_add_two]
  simp only [eq_true hc, ite_true]
  ring

end OddPartHooksQuZangConjectureFails.CompB
