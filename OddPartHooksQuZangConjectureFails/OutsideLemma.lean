/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.Defs
public import OddPartHooksQuZangConjectureFails.Core

/-!
# The Outside-Cell Lemma and the two line clauses

Proves the four parts of the Outside-Cell Lemma (`lem:outside`) for a cell `(i, j)` of an
odd-part partition `l` of `n`, with complement `c = n - hook l i j`:

- `outside_corner` (a): `c = Σ_{r ≥ 2} (λ_r - 1)`, and `c` is even;
- `outside_first_row` (b), for `i = 1` and `j ≥ 2`: `c = (j - 1) + Σ_{r ≥ 2} (λ_r - [λ_r ≥ j])`,
  each row `r ≥ 2` contributing at least `1`;
- `outside_first_col` (c): `c = Σ_{r < i} λ_r + Σ_{r > i} (λ_r - 1)`;
- `outside_interior` (d): `λ_i + (λ'_j - i + 1)(j - 1) ≤ c`, `hook + 2 ≤ c` and `4 ≤ c`;

plus `fails_at_line_iff` (for `k ≥ 3` on the line `n = k + 3`, `b(k, n) < b(k + 1, n)` iff `k ≥ 9`) and
`least_failure_unique` (at `n = 13`, the only even `k ≥ 8`, `k + 1 ≠ 13`, that fails is
`k = 10`). Everything reduces to the universal outside-cell identity of `Core`.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.OutsideLemma

open OddPartHooksQuZangConjectureFails
open OddPartHooksQuZangConjectureFails.Core

/-- With every part at least `1`, the outside count of column `1` is `Σ (a - 1)`. -/
theorem tailOutside_one_eq {tl : List Nat} (hpos : ∀ a ∈ tl, 1 ≤ a) :
    tailOutside tl 1 = (tl.map (fun a => a - 1)).sum := by
  unfold tailOutside
  congr 1
  apply List.map_congr_left
  intro a ha
  simp [hpos a ha]

/-- Each leg row (part `≥ j`) contributes at least `j - 1` outside cells. -/
theorem legCount_mul_le_tailOutside (tl : List Nat) (j : Nat) :
    legCount tl j * (j - 1) ≤ tailOutside tl j := by
  induction tl with
  | nil => simp [legCount, tailOutside]
  | cons a xs ih =>
    simp only [legCount, tailOutside, List.filter_cons, List.map_cons, List.sum_cons]
      at ih ⊢
    by_cases hja : j ≤ a
    · simp only [hja, decide_true, ↓reduceIte, List.length_cons, Nat.succ_mul]
      omega
    · simp only [hja, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

/-- For `i ≥ 2`, row `i` is no wider than row `1`, which lies in `l.take (i - 1)`. -/
theorem getD_le_take_sum {l : List Nat} (hpw : l.Pairwise (· ≥ ·)) {i : Nat}
    (hi : 2 ≤ i) (hi2 : i ≤ l.length) :
    l.getD (i - 1) 0 ≤ (l.take (i - 1)).sum := by
  cases l with
  | nil => simp at hi2; omega
  | cons a xs =>
    have hle := (pairwise_ge_cons.mp hpw).1
    have hge_a : (a :: xs).getD (i - 1) 0 ≤ a := by
      have hmem : (a :: xs)[i - 1]'(by simp at hi2 ⊢; omega) ∈ a :: xs :=
        List.getElem_mem _
      rw [getD_eq_getElem (by simp at hi2 ⊢; omega)]
      rcases List.mem_cons.mp hmem with h | h
      · omega
      · exact hle _ h
    have htake : a ≤ ((a :: xs).take (i - 1)).sum := by
      cases hk : i - 1 with
      | zero => omega
      | succ m =>
        simp only [List.take_succ_cons, List.sum_cons]
        omega
    omega

/-- Part (a): the corner `(1, 1)`. -/
theorem outside_corner {n : Nat} {l : List Nat} (hl : l ∈ oddParts n)
    (hc : (1, 1) ∈ cells l) :
    n - hook l 1 1 = ((l.drop 1).map (fun a => a - 1)).sum ∧ (n - hook l 1 1) % 2 = 0 := by
  obtain ⟨hpw, hodd, hsum⟩ := mem_oddParts.mp hl
  have hid := outside_cell_identity hpw hc
  have hodd' : ∀ a ∈ l.drop 1, a % 2 = 1 := fun a ha => hodd a (List.mem_of_mem_drop ha)
  have heq := tailOutside_one_eq (tl := l.drop 1) (fun a ha => by have := hodd' a ha; omega)
  have hev := tailOutside_one_even hodd'
  simp only [Nat.sub_self, List.take_zero, List.sum_nil] at hid
  refine ⟨?_, ?_⟩ <;> omega

/-- Part (b): the first row, `i = 1`, `j ≥ 2`. -/
theorem outside_first_row {n : Nat} {l : List Nat} {j : Nat} (hl : l ∈ oddParts n)
    (hc : (1, j) ∈ cells l) (hj : 2 ≤ j) :
    n - hook l 1 j = (j - 1) + ((l.drop 1).map (fun a => a - if j ≤ a then 1 else 0)).sum ∧
      ∀ a ∈ l.drop 1, 1 ≤ a - if j ≤ a then 1 else 0 := by
  obtain ⟨hpw, hodd, hsum⟩ := mem_oddParts.mp hl
  have hid := outside_cell_identity hpw hc
  simp only [Nat.sub_self, List.take_zero, List.sum_nil] at hid
  refine ⟨?_, ?_⟩
  · unfold tailOutside at hid
    omega
  · intro a ha
    have := hodd a (List.mem_of_mem_drop ha)
    by_cases hja : j ≤ a
    · simp only [hja, ↓reduceIte]; omega
    · simp only [hja, ↓reduceIte]; omega

/-- Part (c): the first column, `j = 1`, `i ≥ 2`. -/
theorem outside_first_col {n : Nat} {l : List Nat} {i : Nat} (hl : l ∈ oddParts n)
    (hc : (i, 1) ∈ cells l) (hi : 2 ≤ i) :
    n - hook l i 1 = (l.take (i - 1)).sum + ((l.drop i).map (fun a => a - 1)).sum := by
  have _ := hi
  obtain ⟨hpw, hodd, hsum⟩ := mem_oddParts.mp hl
  have hid := outside_cell_identity hpw hc
  have heq := tailOutside_one_eq (tl := l.drop i)
    (fun a ha => by have := hodd a (List.mem_of_mem_drop ha); omega)
  omega

/-- Part (d): an interior cell, `i ≥ 2`, `j ≥ 2`. -/
theorem outside_interior {n : Nat} {l : List Nat} {i j : Nat} (hl : l ∈ oddParts n)
    (hc : (i, j) ∈ cells l) (hi : 2 ≤ i) (hj : 2 ≤ j) :
    l.getD (i - 1) 0 + (conj l j - i + 1) * (j - 1) ≤ n - hook l i j ∧
      hook l i j + 2 ≤ n - hook l i j ∧ 4 ≤ n - hook l i j := by
  obtain ⟨hpw, hodd, hsum⟩ := mem_oddParts.mp hl
  have hid := outside_cell_identity hpw hc
  rcases mem_cells.mp hc with ⟨hi1, hi2, hj1, hj2⟩
  have hconj := conj_eq_add_legCount hpw hi1 hi2 hj2
  have hrow1 := getD_le_take_sum hpw hi hi2
  have hleg := legCount_mul_le_tailOutside (l.drop i) j
  have h4 := interior_outside_ge_four hpw hodd hc hi hj
  have hleg' : conj l j - i = legCount (l.drop i) j := by omega
  have hmul : (conj l j - i + 1) * (j - 1) = legCount (l.drop i) j * (j - 1) + (j - 1) := by
    rw [hleg', Nat.succ_mul]
  have hge : legCount (l.drop i) j ≤ legCount (l.drop i) j * (j - 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hhook : hook l i j = (l.getD (i - 1) 0 - j) + legCount (l.drop i) j + 1 := by
    unfold hook; omega
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- On the line `n = k + 3` (`k ≥ 3`), `b(k, n) < b(k + 1, n)` exactly when `k ≥ 9`. -/
theorem fails_at_line_iff (k : Nat) (hk : 3 ≤ k) :
    b k (k + 3) < b (k + 1) (k + 3) ↔ 9 ≤ k := by
  obtain ⟨h1, h2⟩ := line_proof k hk
  rw [h1, h2]
  omega

private theorem b_8_9_13 : b 8 13 = 11 ∧ b 9 13 = 10 := by
  decide +kernel

/-- At `n = 13`, the only even `k ≥ 8` with `k + 1 ≠ 13` and `b(k, 13) < b(k + 1, 13)` is
`k = 10`. -/
theorem least_failure_unique (k : Nat) (he : k % 2 = 0) (hk : 8 ≤ k) (hn : 13 ≠ k + 1)
    (hfail : b k 13 < b (k + 1) 13) : k = 10 := by
  by_cases hk14 : 14 ≤ k
  · have h0 := b_eq_zero_of_lt (H := k + 1) (n := 13) (by omega)
    omega
  · have hk810 : k = 8 ∨ k = 10 := by omega
    rcases hk810 with rfl | rfl
    · obtain ⟨h8, h9⟩ := b_8_9_13
      have h9' : b (8 + 1) 13 = 10 := h9
      omega
    · rfl

end OddPartHooksQuZangConjectureFails.OutsideLemma
