/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.CompBDecomp
public import OddPartHooksQuZangConjectureFails.CompDArith

/-!
# First-row bounds for the near-band parity law (Companion D)

Two injections between the first-row configurations `rowList ε c` of Companion B, giving the
universal bounds on `U(c) = R_0(c) − R_1(c − 1)` used by Theorem `thm:compD`:

- `Rrow_one_le_zero`: `R_1(c) ≤ R_0(c + 1)`, by `(j, W, e) ↦ (j + 1, W, e)` for even `j` and
  `(j, W, e) ↦ (j − 1, W ++ [1, 1], e)` for odd `j`;
- `Rrow_odd_excess_le`: `R_0(2s + 1) ≤ R_1(2s) + p(s) + T(s)`. The configurations with odd `j`
  or with at least two parts `1` in `W` come back injectively from `rowList 1 (2s)` (the inverse
  of the map above); the remaining ones, `j = 2u` even with at most one part `1`, inject into
  the pairs `(u − 1, π)` with `π ⊢ s − (u − 1)`, where `π` collects the halves of `e`, the
  halves `⌊x/2⌋ ≥ 1` of the parts of `W` and `ℓ(W)/2` parts `1`; and
  `Σ_{a ≤ s} p(s − a) ≤ p(s) + T(s)` because `τ(j) ≥ 1`.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.CompD

open OddPartHooksQuZangConjectureFails
open OddPartHooksQuZangConjectureFails.CompB

/-- A first-row configuration `(j, W, e)`. -/
abbrev RT := Nat × List Nat × List Nat

/-! ## Counting by injections -/

/-- A duplicate-free list injects into a list no shorter than itself. -/
theorem length_le_of_injOn {α β : Type} {l₁ : List α} {l₂ : List β} (f : α → β)
    (h₁ : l₁.Nodup) (hf : ∀ a ∈ l₁, f a ∈ l₂)
    (hinj : ∀ a ∈ l₁, ∀ b ∈ l₁, f a = f b → a = b) : l₁.length ≤ l₂.length := by
  have hmap : (l₁.map f).Nodup := h₁.map_on (fun x hx y hy hxy => hinj x hx y hy hxy)
  have hsub : l₁.map f ⊆ l₂ := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact hf a ha
  simpa using (hmap.subperm hsub).length_le

/-- Weakly decreasing lists that are permutations of each other are equal. -/
theorem eq_of_perm {l₁ l₂ : List Nat} (h₁ : l₁.Pairwise (· ≥ ·)) (h₂ : l₂.Pairwise (· ≥ ·))
    (h : l₁.Perm l₂) : l₁ = l₂ :=
  CompDArith.eq_of_coe_eq h₁ h₂ (Multiset.coe_eq_coe.mpr h)

/-! ## `R_1(c) ≤ R_0(c + 1)` -/

/-- `(j, W, e) ↦ (j + 1, W, e)` for even `j`, `(j − 1, W ++ [1, 1], e)` for odd `j`. -/
def upRow (y : RT) : RT :=
  if y.1 % 2 = 0 then (y.1 + 1, y.2.1, y.2.2) else (y.1 - 1, y.2.1 ++ [1, 1], y.2.2)

theorem upRow_mem {c : Nat} {y : RT} (hy : y ∈ rowList 1 c) : upRow y ∈ rowList 0 (c + 1) := by
  obtain ⟨j, W, e⟩ := y
  obtain ⟨hj1, hj2, hW, hWpw, hWall, hepw, heall, hpar, hsum⟩ := mem_rowList.mp hy
  unfold upRow
  by_cases hj : j % 2 = 0
  · dsimp only
    rw [ite_eq_left hj]
    refine mem_rowList.mpr ⟨by omega, by omega, by omega, hWpw, fun x hx => ?_, hepw,
      fun x hx => ?_, by omega, by omega⟩
    · have := hWall x hx
      omega
    · have := heall x hx
      omega
  · dsimp only
    rw [ite_eq_right hj]
    have hs : (W ++ [1, 1]).sum = W.sum + 2 := by simp
    refine mem_rowList.mpr ⟨by omega, by omega, by omega, ?_, fun x hx => ?_, hepw,
      fun x hx => ?_, by omega, by omega⟩
    · rw [List.pairwise_append]
      refine ⟨hWpw, by simp, ?_⟩
      intro a ha b hb
      have := (hWall a ha).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      omega
    · rcases List.mem_append.mp hx with hx | hx
      · have := hWall x hx
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        omega
    · have := heall x hx
      omega

theorem upRow_inj {c : Nat} :
    ∀ y ∈ rowList 1 c, ∀ z ∈ rowList 1 c, upRow y = upRow z → y = z := by
  rintro ⟨j, W, e⟩ hy ⟨j', W', e'⟩ hz h
  have hj1 := (mem_rowList.mp hy).1
  have hj1' := (mem_rowList.mp hz).1
  unfold upRow at h
  dsimp only at h
  by_cases hj : j % 2 = 0 <;> by_cases hj' : j' % 2 = 0
  · rw [ite_eq_left hj, ite_eq_left hj'] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl, rfl⟩ := h
    rw [show j = j' by omega]
  · rw [ite_eq_left hj, ite_eq_right hj'] at h
    simp only [Prod.mk.injEq] at h
    omega
  · rw [ite_eq_right hj, ite_eq_left hj'] at h
    simp only [Prod.mk.injEq] at h
    omega
  · rw [ite_eq_right hj, ite_eq_right hj'] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, rfl⟩ := h
    rw [List.append_cancel_right h2, show j = j' by omega]

/-- `U(c + 1) ≥ 0`: `R_1(c) ≤ R_0(c + 1)`. -/
theorem Rrow_one_le_zero (c : Nat) : Rrow 1 c ≤ Rrow 0 (c + 1) := by
  rw [← length_rowList, ← length_rowList]
  exact length_le_of_injOn upRow (nodup_rowList 1 c) (fun y hy => upRow_mem hy) upRow_inj

/-! ## The configurations coming from `rowList 1 c` -/

/-- `j` is odd, or `W` has at least two parts `1`. -/
def isUp (y : RT) : Bool := y.1 % 2 == 1 || decide (2 ≤ y.2.1.count 1)

/-- The inverse of `upRow`: `(j − 1, W, e)` for odd `j`, `(j + 1, W − {1, 1}, e)` otherwise. -/
def downRow (y : RT) : RT :=
  if y.1 % 2 = 1 then (y.1 - 1, y.2.1, y.2.2) else (y.1 + 1, (y.2.1.erase 1).erase 1, y.2.2)

theorem isUp_iff {y : RT} : isUp y = true ↔ y.1 % 2 = 1 ∨ 2 ≤ y.2.1.count 1 := by
  simp [isUp]

theorem perm_erase_two {W : List Nat} (h : 2 ≤ W.count 1) :
    W.Perm (1 :: 1 :: (W.erase 1).erase 1) := by
  have h1 : 1 ∈ W := List.count_pos_iff.mp (by omega)
  have h2 : 1 ∈ W.erase 1 := by
    apply List.count_pos_iff.mp
    rw [List.count_erase_self]
    omega
  exact (List.perm_cons_erase h1).trans (List.Perm.cons 1 (List.perm_cons_erase h2))

theorem downRow_mem {c : Nat} {y : RT} (hy : y ∈ rowList 0 (c + 1)) (hu : isUp y = true) :
    downRow y ∈ rowList 1 c := by
  obtain ⟨j, W, e⟩ := y
  obtain ⟨hj1, hj2, hW, hWpw, hWall, hepw, heall, hpar, hsum⟩ := mem_rowList.mp hy
  unfold downRow
  by_cases hj : j % 2 = 1
  · dsimp only
    rw [ite_eq_left hj]
    refine mem_rowList.mpr ⟨by omega, by omega, by omega, hWpw, fun x hx => ?_, hepw,
      fun x hx => ?_, by omega, by omega⟩
    · have := hWall x hx
      omega
    · have := heall x hx
      omega
  · dsimp only
    rw [ite_eq_right hj]
    have hc : 2 ≤ W.count 1 := by
      rcases isUp_iff.mp hu with h | h
      · exact absurd h hj
      · exact h
    have hp := perm_erase_two hc
    have hs : W.sum = ((W.erase 1).erase 1).sum + 2 := by
      rw [hp.sum_eq]
      simp only [List.sum_cons]
      omega
    have hsub : ((W.erase 1).erase 1).Sublist W :=
      (List.erase_sublist).trans List.erase_sublist
    refine mem_rowList.mpr ⟨by omega, by omega, by omega, hWpw.sublist hsub,
      fun x hx => ?_, hepw, fun x hx => ?_, by omega, by omega⟩
    · have := hWall x (hsub.subset hx)
      omega
    · have := heall x hx
      omega

theorem downRow_inj {c : Nat} :
    ∀ y ∈ (rowList 0 (c + 1)).filter isUp, ∀ z ∈ (rowList 0 (c + 1)).filter isUp,
      downRow y = downRow z → y = z := by
  rintro ⟨j, W, e⟩ hy ⟨j', W', e'⟩ hz h
  obtain ⟨hy, hu⟩ := List.mem_filter.mp hy
  obtain ⟨hz, hu'⟩ := List.mem_filter.mp hz
  have hy' := mem_rowList.mp hy
  have hz' := mem_rowList.mp hz
  unfold downRow at h
  dsimp only at h
  by_cases hj : j % 2 = 1 <;> by_cases hj' : j' % 2 = 1
  · rw [ite_eq_left hj, ite_eq_left hj'] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl, rfl⟩ := h
    rw [show j = j' by omega]
  · rw [ite_eq_left hj, ite_eq_right hj'] at h
    simp only [Prod.mk.injEq] at h
    omega
  · rw [ite_eq_right hj, ite_eq_left hj'] at h
    simp only [Prod.mk.injEq] at h
    omega
  · rw [ite_eq_right hj, ite_eq_right hj'] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, rfl⟩ := h
    have hc : 2 ≤ W.count 1 := by
      rcases isUp_iff.mp hu with h | h
      · exact absurd h hj
      · exact h
    have hc' : 2 ≤ W'.count 1 := by
      rcases isUp_iff.mp hu' with h | h
      · exact absurd h hj'
      · exact h
    have hp : W.Perm W' := by
      refine (perm_erase_two hc).trans ?_
      rw [h2]
      exact (perm_erase_two hc').symm
    rw [eq_of_perm hy'.2.2.2.1 hz'.2.2.2.1 hp, show j = j' by omega]

/-- The configurations with odd `j` or two parts `1` number at most `R_1(c)`. -/
theorem length_filter_isUp_le (c : Nat) :
    ((rowList 0 (c + 1)).filter isUp).length ≤ Rrow 1 c := by
  rw [← length_rowList]
  exact length_le_of_injOn downRow ((nodup_rowList 0 (c + 1)).filter _)
    (fun y hy => downRow_mem (List.mem_filter.mp hy).1 (List.mem_filter.mp hy).2) downRow_inj

/-! ## The remaining configurations: `j` even, at most one part `1` -/

/-- The halves `⌊x/2⌋ ≥ 1` of the parts of `W`. -/
def halfOdd (W : List Nat) : List Nat := (W.map (· / 2)).filter (fun x => decide (1 ≤ x))

/-- The code `(j/2 − 1, e/2 ⊎ halfOdd W ⊎ {1^{ℓ(W)/2}})` of a configuration. -/
def compCode (y : RT) : Nat × Multiset Nat :=
  (y.1 / 2 - 1,
    ((y.2.2.map (· / 2) ++ halfOdd y.2.1 ++ List.replicate (y.2.1.length / 2) 1 : List Nat) :
      Multiset Nat))

/-- The codes: pairs `(a, π)` with `a ≤ s` and `π ⊢ s − a`. -/
noncomputable def codeSet (s : Nat) : Finset (Nat × Multiset Nat) :=
  (Finset.range (s + 1)).biUnion (fun a => (CompDArith.PS (s - a)).image (fun M => (a, M)))

theorem card_codeSet_le (s : Nat) :
    (codeSet s).card ≤ ∑ a ∈ Finset.range (s + 1), pcount (s - a) := by
  unfold codeSet
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun a _ => ?_))
  rw [← CompDArith.card_PS]
  exact Finset.card_image_le

theorem sum_halfOdd : ∀ {W : List Nat}, (∀ x ∈ W, x % 2 = 1) →
    W.sum = 2 * (halfOdd W).sum + W.length
  | [], _ => rfl
  | x :: W, h => by
    have ih := sum_halfOdd (W := W) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (by simp)
    unfold halfOdd at ih ⊢
    by_cases h1 : 1 ≤ x / 2
    · simp only [List.map_cons, List.filter_cons, h1, decide_true, ite_true, List.sum_cons,
        List.length_cons]
      omega
    · simp only [List.map_cons, List.filter_cons, h1, decide_false, Bool.false_eq_true,
        ite_false, List.sum_cons, List.length_cons]
      omega

theorem length_halfOdd : ∀ {W : List Nat}, (∀ x ∈ W, 1 ≤ x) →
    (halfOdd W).length + W.count 1 = W.length
  | [], _ => rfl
  | x :: W, h => by
    have ih := length_halfOdd (W := W) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (by simp)
    unfold halfOdd at ih ⊢
    by_cases h1 : 1 ≤ x / 2
    · have hx1 : x ≠ 1 := by omega
      simp only [List.map_cons, List.filter_cons, h1, decide_true, ite_true, List.length_cons,
        List.count_cons_of_ne hx1]
      omega
    · have hx1 : x = 1 := by omega
      subst hx1
      simp only [List.map_cons, List.filter_cons, h1, decide_false, Bool.false_eq_true,
        ite_false, List.length_cons, List.count_cons_self]
      omega

theorem perm_halfOdd : ∀ {W : List Nat}, (∀ x ∈ W, 1 ≤ x ∧ x % 2 = 1) →
    W.Perm ((halfOdd W).map (fun x => 2 * x + 1) ++ List.replicate (W.count 1) 1)
  | [], _ => List.Perm.refl _
  | x :: W, h => by
    have ih := perm_halfOdd (W := W) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (by simp)
    unfold halfOdd at ih ⊢
    by_cases h1 : 1 ≤ x / 2
    · have hx1 : x ≠ 1 := by omega
      simp only [List.map_cons, List.filter_cons, h1, decide_true, ite_true,
        List.count_cons_of_ne hx1, List.cons_append]
      rw [show 2 * (x / 2) + 1 = x by omega]
      exact ih.cons x
    · have hx1 : x = 1 := by omega
      subst hx1
      simp only [List.map_cons, List.filter_cons, h1, decide_false, Bool.false_eq_true,
        ite_false, List.count_cons_self, List.replicate_succ]
      exact (ih.cons 1).trans List.perm_middle.symm

theorem sum_half_even : ∀ {e : List Nat}, (∀ x ∈ e, x % 2 = 0) →
    e.sum = 2 * (e.map (· / 2)).sum
  | [], _ => rfl
  | x :: e, h => by
    have ih := sum_half_even (e := e) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (by simp)
    simp only [List.map_cons, List.sum_cons]
    omega

theorem map_half_even : ∀ {e : List Nat}, (∀ x ∈ e, x % 2 = 0) →
    (e.map (· / 2)).map (2 * ·) = e
  | [], _ => rfl
  | x :: e, h => by
    have ih := map_half_even (e := e) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (by simp)
    simp only [List.map_cons, ih]
    rw [show 2 * (x / 2) = x by omega]

/-- With `j = 2` every part of `W` is `1`, so at most one part `1` forces an odd length or
`W = []`. -/
theorem length_of_two {W : List Nat} (h : ∀ x ∈ W, 1 ≤ x ∧ x < 2) : W.count 1 = W.length :=
  List.count_eq_length.mpr (fun x hx => by have := h x hx; omega)

theorem compCode_mem {s : Nat} {y : RT} (hy : y ∈ (rowList 0 (2 * s + 1)).filter (fun y => !isUp y)) :
    compCode y ∈ codeSet s := by
  obtain ⟨j, W, e⟩ := y
  obtain ⟨hy, hu⟩ := List.mem_filter.mp hy
  obtain ⟨hj1, hj2, hW, hWpw, hWall, hepw, heall, hpar, hsum⟩ := mem_rowList.mp hy
  have hu' : ¬ (j % 2 = 1 ∨ 2 ≤ W.count 1) := fun h => by
    have := (isUp_iff (y := (j, W, e))).mpr h
    simp [this] at hu
  have hWodd : ∀ x ∈ W, x % 2 = 1 := fun x hx => (hWall x hx).2.1
  have heven : ∀ x ∈ e, x % 2 = 0 := fun x hx => (heall x hx).2.1
  have h1 := sum_halfOdd hWodd
  have h2 := sum_half_even heven
  unfold codeSet compCode
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  refine ⟨j / 2 - 1, by omega, _, CompDArith.mem_PS.mpr ⟨fun a ha => ?_, ?_⟩, rfl⟩
  · rcases List.mem_append.mp (Multiset.mem_coe.mp ha) with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        have := heall x hx
        omega
      · exact of_decide_eq_true (List.mem_filter.mp ha).2
    · rw [List.eq_of_mem_replicate ha]
  · rw [Multiset.sum_coe, List.sum_append, List.sum_append, List.sum_replicate, smul_eq_mul,
      Nat.mul_one]
    omega

theorem compCode_inj {s : Nat} :
    ∀ y ∈ (rowList 0 (2 * s + 1)).filter (fun y => !isUp y),
      ∀ z ∈ (rowList 0 (2 * s + 1)).filter (fun y => !isUp y), compCode y = compCode z → y = z := by
  rintro ⟨j, W, e⟩ hy ⟨j', W', e'⟩ hz h
  obtain ⟨hy, hu⟩ := List.mem_filter.mp hy
  obtain ⟨hz, hu'⟩ := List.mem_filter.mp hz
  obtain ⟨hj1, hj2, hW, hWpw, hWall, hepw, heall, hpar, hsum⟩ := mem_rowList.mp hy
  obtain ⟨hj1', hj2', hW', hWpw', hWall', hepw', heall', hpar', hsum'⟩ := mem_rowList.mp hz
  have hn : ¬ (j % 2 = 1 ∨ 2 ≤ W.count 1) := fun h => by
    have := (isUp_iff (y := (j, W, e))).mpr h
    simp [this] at hu
  have hn' : ¬ (j' % 2 = 1 ∨ 2 ≤ W'.count 1) := fun h => by
    have := (isUp_iff (y := (j', W', e'))).mpr h
    simp [this] at hu'
  unfold compCode at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hjj, hM⟩ := h
  have hjj' : j = j' := by omega
  subst hjj'
  have hp := Multiset.coe_eq_coe.mp hM
  have hWodd : ∀ x ∈ W, x % 2 = 1 := fun x hx => (hWall x hx).2.1
  have hWodd' : ∀ x ∈ W', x % 2 = 1 := fun x hx => (hWall' x hx).2.1
  have heven : ∀ x ∈ e, x % 2 = 0 := fun x hx => (heall x hx).2.1
  have heven' : ∀ x ∈ e', x % 2 = 0 := fun x hx => (heall' x hx).2.1
  -- the lengths of `W`, `W'` are even
  have hlen := sum_halfOdd hWodd
  have hlen' := sum_halfOdd hWodd'
  have hes := sum_half_even heven
  have hes' := sum_half_even heven'
  -- a nonempty block of ones coming from `V.length / 2` forces `j ≥ 4`
  have hW2 : ∀ {V : List Nat}, (∀ x ∈ V, 1 ≤ x ∧ x % 2 = 1 ∧ x < j) → ¬ 2 ≤ V.count 1 →
      V.length % 2 = 0 → V.length / 2 ≠ 0 → 4 ≤ j := by
    intro V hV hc hl hl0
    by_contra hj
    have := length_of_two (W := V) (fun x hx => by have := hV x hx; omega)
    omega
  -- the parts `≥ j/2` are the halves of `e`
  have hhi : ∀ {V f : List Nat}, (∀ x ∈ V, 1 ≤ x ∧ x % 2 = 1 ∧ x < j) → ¬ 2 ≤ V.count 1 →
      V.length % 2 = 0 → (∀ x ∈ f, 1 ≤ x ∧ x % 2 = 0 ∧ j ≤ x + 1) →
      (f.map (· / 2) ++ halfOdd V ++ List.replicate (V.length / 2) 1).filter
          (fun x => decide (j / 2 ≤ x)) = f.map (· / 2) ∧
        (f.map (· / 2) ++ halfOdd V ++ List.replicate (V.length / 2) 1).filter
          (fun x => decide (x < j / 2)) = halfOdd V ++ List.replicate (V.length / 2) 1 := by
    intro V f hV hc hl hf
    have hrep : ∀ x ∈ List.replicate (V.length / 2) 1, x < j / 2 := by
      intro x hx
      have h4 := hW2 hV hc hl (List.mem_replicate.mp hx).1
      rw [(List.mem_replicate.mp hx).2]
      omega
    have hhalf : ∀ x ∈ halfOdd V, x < j / 2 := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hx).1
      have := hV y hy
      omega
    have hfh : ∀ x ∈ f.map (· / 2), j / 2 ≤ x := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have := hf y hy
      omega
    rw [List.filter_append, List.filter_append, List.filter_append, List.filter_append]
    refine ⟨?_, ?_⟩
    · rw [List.filter_eq_self.mpr (fun x hx => by simpa using hfh x hx),
        List.filter_eq_nil_iff.mpr (fun x hx => by simpa using hhalf x hx),
        List.filter_eq_nil_iff.mpr (fun x hx => by simpa using hrep x hx)]
      simp
    · rw [List.filter_eq_nil_iff.mpr (fun x hx => by have := hfh x hx; simp; omega),
        List.filter_eq_self.mpr (fun x hx => by simpa using hhalf x hx),
        List.filter_eq_self.mpr (fun x hx => by simpa using hrep x hx)]
      simp
  have hlW : W.length % 2 = 0 := by omega
  have hlW' : W'.length % 2 = 0 := by omega
  have hc : ¬ 2 ≤ W.count 1 := fun h => hn (Or.inr h)
  have hc' : ¬ 2 ≤ W'.count 1 := fun h => hn' (Or.inr h)
  obtain ⟨hA, hB⟩ := hhi hWall hc hlW heall
  obtain ⟨hA', hB'⟩ := hhi hWall' hc' hlW' heall'
  have he := hp.filter (fun x => decide (j / 2 ≤ x))
  rw [hA, hA'] at he
  have he2 := he.map (2 * ·)
  rw [map_half_even heven, map_half_even heven'] at he2
  have hee : e = e' := eq_of_perm hepw hepw' he2
  subst hee
  have hw := hp.filter (fun x => decide (x < j / 2))
  rw [hB, hB'] at hw
  have hl1 := length_halfOdd (W := W) (fun x hx => (hWall x hx).1)
  have hl1' := length_halfOdd (W := W') (fun x hx => (hWall' x hx).1)
  have hwl := hw.length_eq
  simp only [List.length_append, List.length_replicate] at hwl
  have hr : W.length / 2 = W'.length / 2 := by omega
  have hz : W.count 1 = W'.count 1 := by omega
  rw [hr] at hw
  have hh := List.perm_append_right_iff _ |>.mp hw
  have hWW : W.Perm W' := by
    refine (perm_halfOdd (fun x hx => ⟨(hWall x hx).1, (hWall x hx).2.1⟩)).trans ?_
    refine List.Perm.trans ?_
      (perm_halfOdd (fun x hx => ⟨(hWall' x hx).1, (hWall' x hx).2.1⟩)).symm
    rw [hz]
    exact (hh.map _).append_right _
  rw [eq_of_perm hWpw hWpw' hWW]

/-- `τ(j) ≥ 1` for `j ≥ 1`. -/
theorem tauL_pos {j : Nat} (hj : 1 ≤ j) : 0 < CompDArith.tauL j := by
  rw [CompDArith.tauL_eq]
  exact Finset.card_pos.mpr ⟨j, Nat.mem_divisors_self j (by omega)⟩

/-- `Σ_{a=0}^{s} p(s − a) ≤ p(s) + T(s)`. -/
theorem sum_pcount_le (s : Nat) :
    ∑ a ∈ Finset.range (s + 1), pcount (s - a) ≤ pcount s + Tcount s := by
  rw [Finset.sum_range_succ', CompDArith.Tcount_eq_sum_tau, CompDArith.sum_range'_eq,
    CompDArith.sum_Icc_one]
  have h : ∑ a ∈ Finset.range s, pcount (s - (a + 1)) ≤
      ∑ i ∈ Finset.range s, CompDArith.tauL (i + 1) * pcount (s - (i + 1)) :=
    Finset.sum_le_sum (fun i _ => Nat.le_mul_of_pos_left _ (tauL_pos (by omega)))
  rw [Nat.sub_zero]
  omega

/-- `U(2s + 1) ≤ p(s) + T(s)`: `R_0(2s + 1) ≤ R_1(2s) + p(s) + T(s)`. -/
theorem Rrow_odd_excess_le (s : Nat) :
    Rrow 0 (2 * s + 1) ≤ Rrow 1 (2 * s) + pcount s + Tcount s := by
  rw [← length_rowList 0, List.length_eq_length_filter_add isUp]
  have h1 := length_filter_isUp_le (2 * s)
  have h2 : ((rowList 0 (2 * s + 1)).filter (fun y => !isUp y)).length ≤ (codeSet s).card := by
    rw [← Finset.length_toList]
    exact length_le_of_injOn compCode ((nodup_rowList 0 (2 * s + 1)).filter _)
      (fun y hy => Finset.mem_toList.mpr (compCode_mem hy)) compCode_inj
  have h3 := card_codeSet_le s
  have h4 := sum_pcount_le s
  omega

end OddPartHooksQuZangConjectureFails.CompD
