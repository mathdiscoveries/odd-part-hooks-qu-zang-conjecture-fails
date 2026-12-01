/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.SpecDefsAsymp

/-!
# Laurent-coefficient subtraction and crossing algebra (`CompCAsymp`)

Pure-`Init` proofs (no Mathlib) of the exact finite identities in the proof of Theorem
`thm:compC-asymp`: the Laurent differences `D_a`, `D_e`, `D_f` of Equation `eq:laurent`
(over `Rat`), and the algebra of the model function `F_k(y)` and its root approximation
`y_2(k)` (over any core ordered field, so in particular over `ℝ`).

The Laurent proofs reindex the sum `A_{H+1}` by `A ↦ A + 2`, which turns its tail into the
first `H − 1` terms of `A_H`, leaving three explicit terms. The field proofs rewrite divisions
as products with the inverse atoms `k⁻¹`, `(k + 1)⁻¹`, `y⁻¹` and hand the resulting polynomial
identities and linear inequalities to `grind`.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace OddPartHooksQuZangConjectureFails.CompCAsymp

open OddPartHooksQuZangConjectureFails.Spec

/-! ## The Laurent differences (Equation `eq:laurent`) -/

theorem sum_append' (l1 l2 : List Rat) : (l1 ++ l2).sum = l1.sum + l2.sum := by
  induction l1 with
  | nil => simp only [List.nil_append, List.sum_nil]; grind
  | cons a l ih => simp only [List.cons_append, List.sum_cons, ih]; grind

theorem sum_last (f : Nat → Rat) (n : Nat) :
    ((List.range (n + 1)).map f).sum = ((List.range n).map f).sum + f n := by
  rw [List.range_succ, List.map_append, sum_append']
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; grind

theorem sum_shift2 (f : Nat → Rat) (n : Nat) :
    ((List.range (n + 2)).map f).sum = f 0 + f 1 + ((List.range n).map (fun A => f (A + 2))).sum := by
  rw [List.range_succ_eq_map, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, List.sum_cons]
  have : (f ∘ Nat.succ ∘ Nat.succ) = fun A => f (A + 2) := by funext A; rfl
  simp only [Function.comp_def] at *
  grind

/-- The `A`-th summand `1/(2(H − ⌈A/2⌉))` of `laurentA H`. -/
@[expose] def tA (H A : Nat) : Rat := 1 / (2 * ((H - (A + 1) / 2 : Nat) : Rat))

theorem laurentA_eq (H : Nat) : laurentA H = ((List.range H).map (tA H)).sum := rfl

/-- Reindexing `A ↦ A + 2` in `A_{n+2}` leaves three terms of `A_{n+1} − A_{n+2}`. -/
theorem laurentA_diff (n : Nat) :
    laurentA (n + 1) - laurentA (n + 2) = tA (n + 1) n - tA (n + 2) 0 - tA (n + 2) 1 := by
  rw [laurentA_eq, laurentA_eq, sum_last, sum_shift2]
  have : (fun A => tA (n + 2) (A + 2)) = tA (n + 1) := by
    funext A; unfold tA
    have h : n + 2 - (A + 2 + 1) / 2 = n + 1 - (A + 1) / 2 := by omega
    rw [h]
  rw [this]; grind

theorem tA_last (m : Nat) (r : Nat) (hr : r < 2) :
    tA (2 * m + r + 1) (2 * m + r) = 1 / (2 * ((m : Rat) + 1)) := by
  unfold tA
  have h : 2 * m + r + 1 - (2 * m + r + 1) / 2 = m + 1 := by omega
  rw [h]; grind

theorem tA_zero (n : Nat) : tA (n + 2) 0 = 1 / (2 * ((n : Rat) + 2)) := by
  unfold tA; simp only [Nat.zero_add, Nat.reduceDiv, Nat.sub_zero]; grind

theorem tA_one (n : Nat) : tA (n + 2) 1 = 1 / (2 * ((n : Rat) + 1)) := by
  unfold tA
  have h : n + 2 - (1 + 1) / 2 = n + 1 := by omega
  rw [h]; grind

theorem half_split (n : Nat) : ∃ m r, r < 2 ∧ n = 2 * m + r :=
  ⟨n / 2, n % 2, Nat.mod_lt _ (by omega), by omega⟩

theorem laurent_Da (k : Nat) (hk : 1 ≤ k) :
    laurentA k - laurentA (k + 1) = eqDa (if k % 2 = 0 then (1 : Rat) else -1) (k : Rat) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [laurentA_diff, tA_zero, tA_one]
  obtain ⟨m, r, hr, rfl⟩ := half_split n
  rw [tA_last m r hr]
  unfold eqDa
  have h2 : (2 * (m : Rat) + 2) ≠ 0 := by grind
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · split
    · exfalso; omega
    · grind
  · split
    · grind
    · exfalso; omega

theorem laurent_De (k : Nat) (hk : 1 ≤ k) :
    laurentE k - laurentE (k + 1) = eqDe (if k % 2 = 0 then (1 : Rat) else -1) (k : Rat) := by
  have h := laurent_Da k hk
  unfold laurentE eqDe
  generalize (if k % 2 = 0 then (1 : Rat) else -1) = s at h ⊢
  rw [← h]; grind

theorem nval_even (m : Nat) : 2 * m * (2 * m) - 2 * m * (2 * m) / 4 = 3 * (m * m) := by
  have sq : 2 * m * (2 * m) = 4 * (m * m) := by grind
  rw [sq]; omega

theorem nval_odd (m : Nat) :
    (2 * m + 1) * (2 * m + 1) - (2 * m + 1) * (2 * m + 1) / 4 = 3 * (m * m) + 3 * m + 1 := by
  have sq : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1 := by grind
  rw [sq]; omega

theorem nval_even' (m : Nat) :
    (2 * m + 1 + 1) * (2 * m + 1 + 1) - (2 * m + 1 + 1) * (2 * m + 1 + 1) / 4 =
      3 * (m * m) + 6 * m + 3 := by
  have sq : (2 * m + 1 + 1) * (2 * m + 1 + 1) = 4 * (m * m) + 8 * m + 4 := by grind
  rw [sq]; omega

theorem laurent_Df (k : Nat) (hk : 1 ≤ k) :
    laurentF k - laurentF (k + 1) = eqDf (if k % 2 = 0 then (1 : Rat) else -1) (k : Rat) := by
  have h := laurent_Da k hk
  unfold laurentF eqDf
  rw [← h]
  rcases Nat.mod_two_eq_zero_or_one k with hp | hp
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    rw [nval_even, nval_odd]
    split
    · grind
    · exfalso; omega
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    rw [nval_odd, nval_even']
    split
    · exfalso; omega
    · grind

/-! ## The crossing algebra of `F_k` (Theorem `thm:compC-asymp`) -/

section Field
variable {α : Type} [Lean.Grind.Field α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α]

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] in
theorem mulne (a b : α) (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases Lean.Grind.Field.of_mul_eq_zero h with h | h <;> contradiction

theorem inv_pos' {a : α} (h : 0 < a) : 0 < a⁻¹ := Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr h

theorem pos_of_mul_pos' (a b : α) (hb : 0 < b) (h : 0 < b * a) : 0 < a := by
  rcases Lean.Grind.OrderedRing.mul_pos_iff.mp h with h | h <;> grind

theorem nonneg_of_mul_nonneg' (a b : α) (hb : 0 < b) (h : 0 ≤ b * a) : 0 ≤ a := by
  rcases Lean.Grind.OrderedRing.mul_nonneg_iff.mp h with h | h <;> grind

theorem Fk_quad (k c y : α) (hk : 0 < k) (hy : y ≠ 0) :
    k * (k + 1) * y * Fk k c y = -(k * (k + 1) * y * y - (k * (k + 1) - c) * y + (k / 2 + 1 / 6)) := by
  have h0 : k ≠ 0 := by grind
  have h1 : k + 1 ≠ 0 := by grind
  have h2 := mulne _ _ h0 h1
  have h3 := mulne _ _ h2 hy
  unfold Fk; grind

theorem Fk_half_pos (k c : α) (hk : 3 ≤ k) (_hc0 : 0 ≤ c) (hc1 : c ≤ 1) : 0 < Fk k c (1 / 2) := by
  have hkk : 3 * k ≤ k * k := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hk (by grind)
  have hq := Fk_quad k c (1 / 2) (by grind) (by grind)
  apply pos_of_mul_pos' _ (k * (k + 1) * (1 / 2))
  · grind
  · grind

/-- `y₂(k) ≥ 1/2` for `k ≥ 2` and `c ≤ 1`. -/
theorem y2_half (k c : α) (hk : 2 ≤ k) (_hc0 : 0 ≤ c) (hc1 : c ≤ 1) : 1 / 2 ≤ y2 k c := by
  have hkk : 2 * k ≤ k * k := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hk (by grind)
  have h0 : k ≠ 0 := by grind
  have hu : k * k⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel h0
  have e : (k * k) * (y2 k c - 1 / 2) = k * k / 2 - k / 2 + 1 / 12 - c := by
    unfold y2
    simp only [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.inv_mul]
    generalize k⁻¹ = u at hu ⊢
    grind
  have := nonneg_of_mul_nonneg' (y2 k c - 1 / 2) (k * k) (by grind) (by grind)
  grind

/-- `F_k(y) − F_k(y') = (y' − y)(1 − (k/2 + 1/6)/(K y y'))`, and the bracket is `≥ 1/2`. -/
theorem Fk_slope (k c y y' : α) (hk : 4 ≤ k) (hy : 1 / 2 ≤ y) (hyy : y ≤ y') :
    (y' - y) / 2 ≤ Fk k c y - Fk k c y' := by
  have hkk : 4 * k ≤ k * k := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hk (by grind)
  have hk0 : 0 < k := by grind
  have hk1 : 0 < k + 1 := by grind
  have hy0 : 0 < y := by grind
  have hy1 : 0 < y' := by grind
  have hu : k * k⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  have hv : (k + 1) * (k + 1)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  have hw : y * y⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  have hw' : y' * y'⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  have pu := inv_pos' hk0
  have pv := inv_pos' hk1
  have pw := inv_pos' hy0
  have pw' := inv_pos' hy1
  have hyy' : 1 / 2 * y' ≤ y * y' := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hy (by grind)
  have hK : k * (k + 1) * (1 / 4) ≤ k * (k + 1) * (y * y') :=
    Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (by grind) (by grind)
  have pt : 0 < k⁻¹ * (k + 1)⁻¹ * y⁻¹ * y'⁻¹ :=
    Lean.Grind.OrderedRing.mul_pos (Lean.Grind.OrderedRing.mul_pos (Lean.Grind.OrderedRing.mul_pos pu pv) pw) pw'
  have hb : (k / 2 + 1 / 6) * (k⁻¹ * (k + 1)⁻¹ * y⁻¹ * y'⁻¹) ≤
      (k * (k + 1) * (y * y') / 2) * (k⁻¹ * (k + 1)⁻¹ * y⁻¹ * y'⁻¹) :=
    Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right (by grind) (by grind)
  have ht1 : k * (k + 1) * (y * y') * (k⁻¹ * (k + 1)⁻¹ * y⁻¹ * y'⁻¹) = 1 := by
    generalize k⁻¹ = u at *
    generalize (k + 1)⁻¹ = v at *
    generalize y⁻¹ = w at *
    generalize y'⁻¹ = w' at *
    grind
  have hb2 : (k / 2 + 1 / 6) * (k⁻¹ * (k + 1)⁻¹ * y⁻¹ * y'⁻¹) ≤ 1 / 2 := by
    generalize k⁻¹ * (k + 1)⁻¹ * y⁻¹ * y'⁻¹ = t at *
    generalize k * (k + 1) * (y * y') = D at *
    grind
  have hn := Lean.Grind.OrderedRing.mul_nonneg (a := y' - y)
    (b := 1 / 2 - (k / 2 + 1 / 6) * (k⁻¹ * (k + 1)⁻¹ * y⁻¹ * y'⁻¹)) (by grind) (by grind)
  have E : Fk k c y - Fk k c y' - (y' - y) / 2 =
      (y' - y) * (1 / 2 - (k / 2 + 1 / 6) * (k⁻¹ * (k + 1)⁻¹ * y⁻¹ * y'⁻¹)) := by
    unfold Fk
    simp only [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.inv_mul]
    generalize k⁻¹ = u at *
    generalize (k + 1)⁻¹ = v at *
    generalize y⁻¹ = w at *
    generalize y'⁻¹ = w' at *
    grind
  generalize (y' - y) * (1 / 2 - (k / 2 + 1 / 6) * (k⁻¹ * (k + 1)⁻¹ * y⁻¹ * y'⁻¹)) = X at *
  grind

theorem Fk_y2 (k c : α) (hk : 2 ≤ k) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    144 * (k * k * k) * (k * (k + 1)) * y2 k c * Fk k c (y2 k c) =
      -((36 - 72 * c) * (k * k) + (132 * c - 11) * k + (144 * c * c - 24 * c + 1)) := by
  have hy := y2_half k c hk hc0 hc1
  have hq := Fk_quad k c (y2 k c) (by grind) (by grind)
  have hu : k * k⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  generalize Fk k c (y2 k c) = F at hq ⊢
  have e : 144 * (k * k * k) * (k * (k + 1)) * y2 k c * F =
      144 * (k * k * k) * (k * (k + 1) * y2 k c * F) := by grind
  rw [e, hq]
  unfold y2
  simp only [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.inv_mul]
  generalize k⁻¹ = u at *
  grind

omit [Std.LawfulOrderLT α] in
theorem cube_pos (k : α) (hk : 0 < k) : 0 < k * k * k :=
  Lean.Grind.OrderedRing.mul_pos (Lean.Grind.OrderedRing.mul_pos hk hk) hk

theorem Fk_y2_small (k c : α) (hk : 5 ≤ k) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    -1 / (k * k * k) ≤ Fk k c (y2 k c) ∧ Fk k c (y2 k c) ≤ 1 / (k * k * k) := by
  have hy := y2_half k c (by grind) hc0 hc1
  have hd := Fk_y2 k c (by grind) hc0 hc1
  have hkk : 5 * k ≤ k * k := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hk (by grind)
  have hk0 : 0 < k := by grind
  have h3 := cube_pos k hk0
  have hK : 0 < k * (k + 1) := Lean.Grind.OrderedRing.mul_pos hk0 (by grind)
  have hKy : k * (k + 1) * (1 / 2) ≤ k * (k + 1) * y2 k c :=
    Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hy (by grind)
  have hD : 0 < 144 * (k * k * k) * (k * (k + 1)) * y2 k c := by
    have := Lean.Grind.OrderedRing.mul_pos h3 (Lean.Grind.OrderedRing.mul_pos hK (show 0 < y2 k c by grind))
    grind
  have c1 : 0 ≤ c * (k * k) := Lean.Grind.OrderedRing.mul_nonneg hc0 (by grind)
  have c2 : c * (k * k) ≤ 1 * (k * k) := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hc1 (by grind)
  have c3 : 0 ≤ c * k := Lean.Grind.OrderedRing.mul_nonneg hc0 (by grind)
  have c4 : c * k ≤ 1 * k := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hc1 (by grind)
  have c5 : c * c ≤ 1 * c := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hc1 hc0
  have c6 : 0 ≤ (12 * c - 1) ^ 2 := Lean.Grind.OrderedRing.sq_nonneg
  have hu : k * k⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  have e1 : 1 / (k * k * k) * (144 * (k * k * k) * (k * (k + 1)) * y2 k c) =
      144 * (k * (k + 1)) * y2 k c := by
    simp only [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.inv_mul]
    generalize y2 k c = Y
    generalize k⁻¹ = u at *
    grind
  have e2 : -1 / (k * k * k) * (144 * (k * k * k) * (k * (k + 1)) * y2 k c) =
      -(144 * (k * (k + 1)) * y2 k c) := by
    have : -1 / (k * k * k) = -(1 / (k * k * k)) := by
      simp only [Lean.Grind.Field.div_eq_mul_inv]; grind
    rw [this, ← e1]; grind
  generalize 144 * (k * k * k) * (k * (k + 1)) * y2 k c = D at *
  generalize Fk k c (y2 k c) = F at *
  constructor
  · apply (Lean.Grind.Field.IsOrdered.mul_le_mul_iff_of_pos_right hD).mp
    grind
  · apply (Lean.Grind.Field.IsOrdered.mul_le_mul_iff_of_pos_right hD).mp
    grind

theorem root_near_y2 (k c y : α) (hk : 5 ≤ k) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hy : 1 / 2 ≤ y)
    (h0 : Fk k c y = 0) :
    y2 k c - 2 / (k * k * k) ≤ y ∧ y ≤ y2 k c + 2 / (k * k * k) := by
  have hy2 := y2_half k c (by grind) hc0 hc1
  have hs := Fk_y2_small k c hk hc0 hc1
  have h3 := inv_pos' (cube_pos k (by grind))
  have e1 : 2 / (k * k * k) = 2 * (1 / (k * k * k)) := by
    simp only [Lean.Grind.Field.div_eq_mul_inv]; grind
  have e2 : -1 / (k * k * k) = -(1 / (k * k * k)) := by
    simp only [Lean.Grind.Field.div_eq_mul_inv]; grind
  have e3 : 1 / (k * k * k) = (k * k * k)⁻¹ := by
    simp only [Lean.Grind.Field.div_eq_mul_inv]; grind
  rw [e1]; rw [e2] at hs
  rcases (Std.le_total : y ≤ y2 k c ∨ y2 k c ≤ y) with h | h
  · have := Fk_slope k c y (y2 k c) (by grind) hy h
    grind
  · have := Fk_slope k c (y2 k c) y (by grind) hy2 h
    grind
theorem nstar_coeff (k c : α) (hk : 0 < k) :
    (k + 1) / k * (y2 k c * y2 k c) = 1 - (7 / 12 + 2 * c) / (k * k) + (1 / 3 - c) / (k * k * k) +
      (c * c + 5 * c / 6 - 11 / 144) / (k * k * k * k) + (c * c - c / 6 + 1 / 144) / (k * k * k * k * k) := by
  have h0 : k ≠ 0 := by grind
  have hu : k * k⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel h0
  unfold y2
  simp only [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.inv_mul]
  generalize k⁻¹ = u at hu ⊢
  grind

theorem crossing_main (k c y : α) (hk : 0 < k) (hy : y ≠ 0) :
    2 * (eqDa (-1) k * (k * (k + 1) * y + 1 / 2 + c) + eqDe (-1) k + eqDf (-1) k / (k * (k + 1) * y)) =
      Fk k c y + 1 / (12 * (k * (k + 1)) * (k * (k + 1)) * y) := by
  have h0 : k ≠ 0 := by grind
  have h1 : k + 1 ≠ 0 := by grind
  have hu : k * k⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel h0
  have hv : (k + 1) * (k + 1)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel h1
  have hw : y * y⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hy
  unfold eqDf eqDe eqDa Fk
  simp only [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.inv_mul]
  generalize k⁻¹ = u at hu ⊢
  generalize (k + 1)⁻¹ = v at hv ⊢
  generalize y⁻¹ = w at hw ⊢
  grind

end Field

end OddPartHooksQuZangConjectureFails.CompCAsymp
