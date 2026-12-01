/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.Defs
import Mathlib.Data.List.Nodup

/-!
# Core combinatorial proofs for `OddPartHooksQuZangConjectureFails`

Proves:
- `mem_oddParts`, `nodup_oddParts`, `mem_cells`, `nodup_cells`
- Universal outside-cell identity:
    `l.sum = hook l i j + (l.take (i - 1)).sum + (j - 1) + tailOutside (l.drop i) j`
- `hook_le_sum` and `b_eq_zero_of_lt` (`b H n = 0` for `H > n`)
- Theorem (i) `witness_proof`
- Theorem (ii) `line_proof`, `fails_at_line_proof`, `conjecture17_false_proof`
- Theorem (iii) `least_failure_proof`

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.Core

open OddPartHooksQuZangConjectureFails

/-! ## Section 1: Characterization of `gen` and `oddParts` -/

lemma pairwise_ge_cons {a : Nat} {l : List Nat} :
    (a :: l).Pairwise (· ≥ ·) ↔ (∀ x ∈ l, x ≤ a) ∧ l.Pairwise (· ≥ ·) := by
  simp only [List.pairwise_cons, ge_iff_le]

lemma mem_gen {f n m : Nat} (hf : n ≤ f) {l : List Nat} :
    l ∈ gen f n m ↔ l.Pairwise (· ≥ ·) ∧ (∀ a ∈ l, a % 2 = 1 ∧ a ≤ m) ∧ l.sum = n := by
  induction f generalizing n m l with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    simp only [gen, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨_, hodd, hsum⟩
      cases l with
      | nil => rfl
      | cons a tl =>
        have ha := (hodd a (by simp)).1
        simp only [List.sum_cons] at hsum
        omega
  | succ f ih =>
    cases n with
    | zero =>
      simp only [gen, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨_, hodd, hsum⟩
        cases l with
        | nil => rfl
        | cons a tl =>
          have ha := (hodd a (by simp)).1
          simp only [List.sum_cons] at hsum
          omega
    | succ n =>
      simp only [gen, List.mem_flatMap, List.mem_filter, List.mem_range'_1, List.mem_map,
        beq_iff_eq]
      constructor
      · rintro ⟨a, ⟨⟨ha1, ha_lt⟩, ha_odd⟩, tl, htl, rfl⟩
        have htl' := (ih (n := n + 1 - a) (m := a) (by omega)).mp htl
        rcases htl' with ⟨hpw, hall, hsum⟩
        refine ⟨pairwise_ge_cons.mpr ⟨fun x hx => (hall x hx).2, hpw⟩, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨ha_odd, by omega⟩
          · exact ⟨(hall x hx').1, Nat.le_trans (hall x hx').2 (by omega)⟩
        · simp only [List.sum_cons]
          omega
      · rintro ⟨hpw, hall, hsum⟩
        cases l with
        | nil => simp at hsum
        | cons a tl =>
          rcases pairwise_ge_cons.mp hpw with ⟨hle, hpw'⟩
          have ha := hall a (by simp)
          simp only [List.sum_cons] at hsum
          refine ⟨a, ⟨⟨by omega, by omega⟩, ha.1⟩, tl, ?_, rfl⟩
          exact (ih (n := n + 1 - a) (m := a) (by omega)).mpr
            ⟨hpw', fun x hx => ⟨(hall x (List.mem_cons_of_mem a hx)).1, hle x hx⟩, by omega⟩

lemma nodup_gen (f n m : Nat) : (gen f n m).Nodup := by
  induction f generalizing n m with
  | zero =>
    cases n <;> simp [gen]
  | succ f ih =>
    cases n with
    | zero => simp [gen]
    | succ n =>
      simp only [gen]
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro a _
        exact (ih (n + 1 - a) a).map (fun _ _ h => List.cons.inj h |>.2)
      · refine ((List.nodup_range').filter _).imp ?_
        intro a b hab
        intro l h1 h2
        simp only [List.mem_map] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩
        rcases h2 with ⟨_, _, hcons⟩
        exact hab (List.cons.inj hcons).1.symm

lemma sum_ge_mem {l : List Nat} {a : Nat} (ha : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have := ih h; omega

theorem mem_oddParts {n : Nat} {l : List Nat} :
    l ∈ oddParts n ↔ IsOddPartition n l := by
  unfold oddParts IsOddPartition
  rw [mem_gen (Nat.le_refl n)]
  constructor
  · rintro ⟨hpw, hall, hsum⟩
    exact ⟨hpw, fun a ha => (hall a ha).1, hsum⟩
  · rintro ⟨hpw, hall, hsum⟩
    exact ⟨hpw, fun a ha => ⟨hall a ha, hsum ▸ sum_ge_mem ha⟩, hsum⟩

theorem nodup_oddParts (n : Nat) : (oddParts n).Nodup := nodup_gen n n n

/-! ## Section 2: Cells, conjugate, and the universal outside-cell identity -/

lemma getD_eq_getElem {l : List Nat} {k : Nat} (hk : k < l.length) :
    l.getD k 0 = l[k] := by
  simp [List.getD, hk]

lemma mem_cells {l : List Nat} {i j : Nat} :
    (i, j) ∈ cells l ↔ 1 ≤ i ∧ i ≤ l.length ∧ 1 ≤ j ∧ j ≤ l.getD (i - 1) 0 := by
  simp only [cells, List.mem_flatMap, List.mem_range'_1, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨i', ⟨hi1, hi2⟩, j', ⟨hj1, hj2⟩, rfl, rfl⟩
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rintro ⟨hi1, hi2, hj1, hj2⟩
    exact ⟨i, ⟨by omega, by omega⟩, j, ⟨by omega, by omega⟩, rfl, rfl⟩

lemma nodup_cells (l : List Nat) : (cells l).Nodup := by
  unfold cells
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro i _
    exact (List.nodup_range').map (fun _ _ h => (Prod.mk.inj h).2)
  · refine (List.nodup_range').imp ?_
    intro i₁ i₂ hne p h1 h2
    simp only [List.mem_map] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩
    rcases h2 with ⟨_, _, h3⟩
    exact hne (Prod.mk.inj h3).1.symm

/-- Number of cells strictly below a row that belong to column `j`. -/
def legCount (tail : List Nat) (j : Nat) : Nat :=
  (tail.filter (fun a => decide (j ≤ a))).length

/-- Outside cells strictly below a row (i.e., cells not in column `j`). -/
def tailOutside (tail : List Nat) (j : Nat) : Nat :=
  (tail.map (fun a => a - if j ≤ a then 1 else 0)).sum

lemma tail_sum_eq (tail : List Nat) (j : Nat) (hj : 1 ≤ j) :
    tail.sum = legCount tail j + tailOutside tail j := by
  induction tail with
  | nil => simp [legCount, tailOutside]
  | cons a tl ih =>
    simp only [List.sum_cons, legCount, tailOutside, List.filter_cons, List.map_cons] at ih ⊢
    by_cases hja : j ≤ a
    · simp only [hja, decide_true, ↓reduceIte, List.length_cons]
      omega
    · simp only [hja, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

lemma sum_eq_take_getD_drop (l : List Nat) (i : Nat) (hi1 : 1 ≤ i) (hi2 : i ≤ l.length) :
    l.sum = (l.take (i - 1)).sum + l.getD (i - 1) 0 + (l.drop i).sum := by
  have h1 : l = l.take (i - 1) ++ l[i - 1] :: l.drop i := by
    have := List.take_append_drop (i - 1) l
    have hd : l.drop (i - 1) = l[i - 1] :: l.drop i := by
      rw [List.drop_eq_getElem_cons (by omega)]
      rw [show i - 1 + 1 = i by omega]
    rw [← hd, this]
  conv_lhs => rw [h1]
  rw [List.sum_append, List.sum_cons, getD_eq_getElem (by omega)]
  omega

lemma conj_eq_add_legCount {l : List Nat} (hpw : l.Pairwise (· ≥ ·))
    {i j : Nat} (hi1 : 1 ≤ i) (hi2 : i ≤ l.length) (hj : j ≤ l.getD (i - 1) 0) :
    conj l j = i + legCount (l.drop i) j := by
  unfold conj legCount
  have hsplit : l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
  conv_lhs => rw [hsplit]
  rw [List.filter_append, List.length_append]
  suffices htake : (l.take i).filter (fun a => decide (j ≤ a)) = l.take i by
    rw [htake, List.length_take, Nat.min_eq_left hi2]
  rw [List.filter_eq_self]
  intro a ha
  simp only [decide_eq_true_eq]
  rw [List.mem_iff_getElem] at ha
  rcases ha with ⟨r, hr, rfl⟩
  rw [List.getElem_take]
  rw [getD_eq_getElem (by omega)] at hj
  have hr_le : r ≤ i - 1 := by
    rw [List.length_take] at hr
    omega
  by_cases hreq : r = i - 1
  · subst hreq; exact hj
  · have hlt : r < i - 1 := by omega
    have hge : l[r] ≥ l[i - 1] := List.pairwise_iff_getElem.mp hpw r (i - 1) (by omega) (by omega) hlt
    omega

/-- **Universal outside-cell identity (Lemma 1)** for any valid partition and cell `(i, j)`. -/
theorem outside_cell_identity {l : List Nat} (hpw : l.Pairwise (· ≥ ·))
    {i j : Nat} (hcell : (i, j) ∈ cells l) :
    l.sum = hook l i j + (l.take (i - 1)).sum + (j - 1) + tailOutside (l.drop i) j := by
  rcases mem_cells.mp hcell with ⟨hi1, hi2, hj1, hj2⟩
  have hconj := conj_eq_add_legCount hpw hi1 hi2 hj2
  have hsum := sum_eq_take_getD_drop l i hi1 hi2
  have htail := tail_sum_eq (l.drop i) j hj1
  unfold hook
  rw [hconj]
  omega

theorem hook_le_sum {l : List Nat} (hpw : l.Pairwise (· ≥ ·))
    {i j : Nat} (hcell : (i, j) ∈ cells l) :
    hook l i j ≤ l.sum := by
  have := outside_cell_identity hpw hcell
  omega

lemma list_sum_eq_zero {l : List Nat} (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.sum_cons, h a (by simp), Nat.zero_add]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

theorem b_eq_zero_of_lt {H n : Nat} (h : n < H) : b H n = 0 := by
  unfold b
  apply list_sum_eq_zero
  intro x hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨l, hl, rfl⟩
  have hl' := mem_oddParts.mp hl
  rw [List.count_eq_zero]
  intro hmem
  simp only [hooks, List.mem_map] at hmem
  rcases hmem with ⟨⟨i, j⟩, hc, hEq⟩
  dsimp only at hEq
  have hle := hook_le_sum hl'.1 hc
  have hsum := hl'.2.2
  omega

/-! ## Section 3: Marked cells list and Lemma 1 bounds -/

/-- All marked cells `(λ, (i, j))` with `λ ∈ oddParts n` and `hook λ i j = H`. -/
def marked (H n : Nat) : List (List Nat × (Nat × Nat)) :=
  (oddParts n).flatMap (fun l =>
    ((cells l).filter (fun c => hook l c.1 c.2 == H)).map (fun c => (l, c)))

lemma length_marked (H n : Nat) : (marked H n).length = b H n := by
  unfold marked b hooks
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro l _
  rw [List.length_map, List.count_eq_length_filter, List.filter_map]
  simp only [List.length_map]
  rfl

lemma nodup_marked (H n : Nat) : (marked H n).Nodup := by
  unfold marked
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro l _
    exact ((nodup_cells l).filter _).map (fun _ _ h => (Prod.mk.inj h).2)
  · refine (nodup_oddParts n).imp ?_
    intro l₁ l₂ hne x h1 h2
    simp only [List.mem_map] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩
    rcases h2 with ⟨_, _, h3⟩
    exact hne (Prod.mk.inj h3).1.symm

lemma mem_marked {H n : Nat} {l : List Nat} {i j : Nat} :
    (l, (i, j)) ∈ marked H n ↔ IsOddPartition n l ∧ (i, j) ∈ cells l ∧ hook l i j = H := by
  simp only [marked, List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq,
    Prod.mk.injEq, mem_oddParts]
  constructor
  · rintro ⟨l', hl', c, ⟨hc, hh⟩, rfl, rfl⟩
    exact ⟨hl', hc, hh⟩
  · rintro ⟨hl', hc, hh⟩
    exact ⟨l, hl', (i, j), ⟨hc, hh⟩, rfl, rfl⟩

lemma nodup_length_eq_of_mem_iff {α : Type*} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length :=
  ((List.perm_ext_iff_of_nodup h₁ h₂).mpr hiff).length_eq

/-! ## Section 4: Helper lemmas on odd-part tails and prefixes -/

lemma tailOutside_one_even {tl : List Nat} (hodd : ∀ a ∈ tl, a % 2 = 1) :
    tailOutside tl 1 % 2 = 0 := by
  induction tl with
  | nil => simp [tailOutside]
  | cons a xs ih =>
    have ha := hodd a (by simp)
    have hxs := ih (fun b hb => hodd b (List.mem_cons_of_mem a hb))
    simp only [tailOutside, List.map_cons, List.sum_cons] at hxs ⊢
    have h1 : 1 ≤ a := by omega
    simp only [h1, ↓reduceIte]
    omega

lemma tailOutside_one_eq_zero_iff {tl : List Nat} (hodd : ∀ a ∈ tl, a % 2 = 1) :
    tailOutside tl 1 = 0 ↔ ∀ a ∈ tl, a = 1 := by
  induction tl with
  | nil => simp [tailOutside]
  | cons a xs ih =>
    have ha := hodd a (by simp)
    have h1 : 1 ≤ a := by omega
    simp only [tailOutside, List.map_cons, List.sum_cons, h1, ↓reduceIte,
      Nat.add_eq_zero_iff, List.mem_cons, forall_eq_or_imp]
    rw [← tailOutside, ih (fun b hb => hodd b (List.mem_cons_of_mem a hb))]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩

lemma eq_replicate_one_of_forall {tl : List Nat} (hall : ∀ a ∈ tl, a = 1) :
    tl = List.replicate tl.length 1 := by
  induction tl with
  | nil => rfl
  | cons a xs ih =>
    have ha : a = 1 := hall a (by simp)
    subst ha
    simp only [List.length_cons, List.replicate_succ]
    congr 1
    exact ih (fun b hb => hall b (List.mem_cons_of_mem 1 hb))

lemma sum_replicate_one (k : Nat) : (List.replicate k 1).sum = k := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]; omega

lemma tailOutside_ge_length {tl : List Nat} (hodd : ∀ a ∈ tl, a % 2 = 1) {j : Nat} (hj : 2 ≤ j) :
    tl.length ≤ tailOutside tl j := by
  induction tl with
  | nil => simp [tailOutside]
  | cons a xs ih =>
    have ha := hodd a (by simp)
    have hxs := ih (fun b hb => hodd b (List.mem_cons_of_mem a hb))
    simp only [tailOutside, List.map_cons, List.sum_cons, List.length_cons] at hxs ⊢
    split_ifs <;> omega

lemma tailOutside_one_eq_two {tl : List Nat} (hpw : tl.Pairwise (· ≥ ·))
    (hodd : ∀ a ∈ tl, a % 2 = 1) (h2 : tailOutside tl 1 = 2) :
    ∃ m : Nat, tl = 3 :: List.replicate m 1 := by
  cases tl with
  | nil => simp [tailOutside] at h2
  | cons a xs =>
    have ha := hodd a (by simp)
    have h1 : 1 ≤ a := by omega
    rcases pairwise_ge_cons.mp hpw with ⟨hle, hpw'⟩
    simp only [tailOutside, List.map_cons, List.sum_cons, h1, ↓reduceIte] at h2
    have hxeven := tailOutside_one_even (fun b hb => hodd b (List.mem_cons_of_mem a hb))
    by_cases ha1 : a = 1
    · subst ha1
      have hxs1 : ∀ b ∈ xs, b = 1 := fun b hb => by
        have := hle b hb; have := hodd b (List.mem_cons_of_mem 1 hb); omega
      have hz := (tailOutside_one_eq_zero_iff (fun b hb => hodd b (List.mem_cons_of_mem 1 hb))).mpr hxs1
      unfold tailOutside at hz
      omega
    · have ha3 : a = 3 := by omega
      subst ha3
      have hz : tailOutside xs 1 = 0 := by unfold tailOutside; omega
      have hxs1 := (tailOutside_one_eq_zero_iff (fun b hb => hodd b (List.mem_cons_of_mem 3 hb))).mp hz
      exact ⟨xs.length, by conv_lhs => rw [eq_replicate_one_of_forall hxs1]⟩

lemma interior_outside_ge_four {l : List Nat} (hpw : l.Pairwise (· ≥ ·))
    (hodd : ∀ a ∈ l, a % 2 = 1) {i j : Nat} (hcell : (i, j) ∈ cells l)
    (hi : 2 ≤ i) (hj : 2 ≤ j) :
    4 ≤ (l.take (i - 1)).sum + (j - 1) + tailOutside (l.drop i) j := by
  rcases mem_cells.mp hcell with ⟨_, hi2, _, hj2⟩
  cases l with
  | nil => simp at hi2; try omega
  | cons a xs =>
    have ha_odd := hodd a (by simp)
    have hle := (pairwise_ge_cons.mp hpw).1
    have hge_a : (a :: xs).getD (i - 1) 0 ≤ a := by
      have hmem : (a :: xs)[i - 1]'(by omega) ∈ a :: xs := List.getElem_mem _
      rw [getD_eq_getElem (by omega)]
      rcases List.mem_cons.mp hmem with h | h
      · omega
      · exact hle _ h
    have ha3 : 3 ≤ a := by omega
    have htake : a ≤ ((a :: xs).take (i - 1)).sum := by
      cases hk : i - 1 with
      | zero => omega
      | succ m =>
        simp only [List.take_succ_cons, List.sum_cons]
        omega
    omega

/-! ## Section 5: Proof of Theorem (ii) `line` (`c = 3` and `c = 2`) -/

/-- Explicit list of the 5 marked cells with hook `n - 3` (for `n ≥ 6`). -/
def explicitC3 (n : Nat) : List (List Nat × (Nat × Nat)) :=
  [ (3 :: List.replicate (n - 3) 1, (2, 1)),
    (3 :: 3 :: List.replicate (n - 6) 1, (2, 1)),
    (List.replicate n 1, (4, 1)) ] ++
  if n % 2 = 1 then
    [ ([n], (1, 4)), ([n - 2, 1, 1], (1, 2)) ]
  else
    [ ([n - 1, 1], (1, 3)), ([n - 3, 3], (1, 2)) ]

lemma length_explicitC3 (n : Nat) : (explicitC3 n).length = 5 := by
  unfold explicitC3; split_ifs <;> rfl

lemma nodup_explicitC3 {n : Nat} (hn : 6 ≤ n) : (explicitC3 n).Nodup := by
  have hdiff : (3 :: List.replicate (n - 3) 1) ≠ (3 :: 3 :: List.replicate (n - 6) 1) := by
    intro hlist
    have h2 := congrArg (fun l => l.getD 1 0) hlist
    cases hm : n - 3 with
    | zero => omega
    | succ m => rw [hm] at h2; simp [List.replicate_succ] at h2
  unfold explicitC3
  split_ifs with hpar <;>
  · simp [List.nodup_cons, hdiff]

lemma isOddPart_replicate_one (n : Nat) : IsOddPartition n (List.replicate n 1) := by
  refine ⟨?_, ?_, sum_replicate_one n⟩
  · induction n with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ, pairwise_ge_cons]
      exact ⟨fun x hx => by rw [List.mem_replicate] at hx; omega, ih⟩
  · intro a ha; rw [List.mem_replicate] at ha; omega

lemma isOddPart_cons_replicate {a n : Nat} (ha_odd : a % 2 = 1) (ha_le : a ≤ n) :
    IsOddPartition n (a :: List.replicate (n - a) 1) := by
  refine ⟨pairwise_ge_cons.mpr ⟨fun x hx => by rw [List.mem_replicate] at hx; omega,
      (isOddPart_replicate_one (n - a)).1⟩, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha_odd
    · rw [List.mem_replicate] at hx'; omega
  · simp [sum_replicate_one]; omega

lemma isOddPart_two_replicate {a b n : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hba : b ≤ a) (hab : a + b ≤ n) :
    IsOddPartition n (a :: b :: List.replicate (n - a - b) 1) := by
  have hsub := isOddPart_cons_replicate (a := b) (n := n - a) hb (by omega)
  have heq : n - a - b = n - a - b := rfl
  refine ⟨pairwise_ge_cons.mpr ⟨fun x hx => ?_, hsub.1⟩, ?_, ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx'
    · exact hba
    · rw [List.mem_replicate] at hx'; omega
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha
    · exact hsub.2.1 x hx'
  · simp [sum_replicate_one]; omega

lemma conj_cons (a : Nat) (l : List Nat) (j : Nat) :
    conj (a :: l) j = (if j ≤ a then 1 else 0) + conj l j := by
  unfold conj
  rw [List.filter_cons]
  by_cases h : j ≤ a
  · simp only [h, decide_true, ↓reduceIte, List.length_cons]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

lemma conj_replicate_one (m j : Nat) : conj (List.replicate m 1) j = if j ≤ 1 then m else 0 := by
  unfold conj
  split_ifs with h
  · rw [List.filter_eq_self.mpr (fun a ha => by rw [List.mem_replicate] at ha; simp [ha.2, h]),
      List.length_replicate]
  · rw [List.filter_eq_nil_iff.mpr (fun a ha => by rw [List.mem_replicate] at ha; simp [ha.2, h])]
    rfl

lemma mem_marked_of_mem_explicitC3 {n : Nat} (hn : 6 ≤ n) {x : List Nat × (Nat × Nat)}
    (hx : x ∈ explicitC3 n) : x ∈ marked (n - 3) n := by
  rcases x with ⟨l, i, j⟩
  rw [mem_marked]
  unfold explicitC3 at hx
  split_ifs at hx with hpar
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨isOddPart_cons_replicate (by decide) (by omega), ?_, ?_⟩
      · rw [mem_cells]
        cases hm : n - 3 with
        | zero => omega
        | succ m => simp [List.replicate_succ]
      · cases hm : n - 3 with
        | zero => omega
        | succ m =>
          unfold hook
          rw [conj_cons, conj_replicate_one, List.replicate_succ]
          simp; omega
    · refine ⟨isOddPart_two_replicate (by decide) (by decide) (by decide) (by omega), ?_, ?_⟩
      · rw [mem_cells]; simp
      · unfold hook
        rw [conj_cons, conj_cons, conj_replicate_one]
        simp; omega
    · refine ⟨isOddPart_replicate_one n, ?_, ?_⟩
      · rw [mem_cells]
        have hg : (List.replicate n 1).getD 3 0 = 1 := by
          rw [getD_eq_getElem (by simp; omega)]; simp
        rw [hg]; simp; omega
      · unfold hook
        have hg : (List.replicate n 1).getD 3 0 = 1 := by
          rw [getD_eq_getElem (by simp; omega)]; simp
        rw [hg, conj_replicate_one]; simp; omega
    · refine ⟨⟨by simp, fun a ha => by simp at ha; subst ha; exact hpar, by simp⟩, ?_, ?_⟩
      · rw [mem_cells]; simp; omega
      · unfold hook conj; simp [show decide (4 ≤ n) = true by simp; omega]; omega
    · refine ⟨isOddPart_two_replicate (a := n - 2) (b := 1) (n := n) (by omega) (by decide) (by omega) (by omega) |> fun h => by
          simpa [show n - (n - 2) - 1 = 1 by omega] using h, ?_, ?_⟩
      · rw [mem_cells]; simp; omega
      · unfold hook conj
        simp [show decide (2 ≤ n - 2) = true by simp; omega]; omega
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨isOddPart_cons_replicate (by decide) (by omega), ?_, ?_⟩
      · rw [mem_cells]
        cases hm : n - 3 with
        | zero => omega
        | succ m => simp [List.replicate_succ]
      · cases hm : n - 3 with
        | zero => omega
        | succ m =>
          unfold hook
          rw [conj_cons, conj_replicate_one, List.replicate_succ]
          simp; omega
    · refine ⟨isOddPart_two_replicate (by decide) (by decide) (by decide) (by omega), ?_, ?_⟩
      · rw [mem_cells]; simp
      · unfold hook
        rw [conj_cons, conj_cons, conj_replicate_one]
        simp; omega
    · refine ⟨isOddPart_replicate_one n, ?_, ?_⟩
      · rw [mem_cells]
        have hg : (List.replicate n 1).getD 3 0 = 1 := by
          rw [getD_eq_getElem (by simp; omega)]; simp
        rw [hg]; simp; omega
      · unfold hook
        have hg : (List.replicate n 1).getD 3 0 = 1 := by
          rw [getD_eq_getElem (by simp; omega)]; simp
        rw [hg, conj_replicate_one]; simp; omega
    · refine ⟨isOddPart_cons_replicate (a := n - 1) (n := n) (by omega) (by omega) |> fun h => by
          simpa [show n - (n - 1) = 1 by omega] using h, ?_, ?_⟩
      · rw [mem_cells]; simp; omega
      · unfold hook conj
        simp [show decide (3 ≤ n - 1) = true by simp; omega]; omega
    · refine ⟨isOddPart_two_replicate (a := n - 3) (b := 3) (n := n) (by omega) (by decide)
          (by omega) (by omega) |> fun h => by simpa [show n - (n - 3) - 3 = 0 by omega] using h, ?_, ?_⟩
      · rw [mem_cells]; simp; omega
      · unfold hook conj
        simp [show decide (2 ≤ n - 3) = true by simp; omega]; omega

lemma mem_explicitC3_of_mem_marked {n : Nat} (hn : 6 ≤ n) {x : List Nat × (Nat × Nat)}
    (hx : x ∈ marked (n - 3) n) : x ∈ explicitC3 n := by
  rcases x with ⟨l, i, j⟩
  rcases mem_marked.mp hx with ⟨⟨hpw, hodd, hsum⟩, hcell, hhook⟩
  have hid := outside_cell_identity hpw hcell
  rcases mem_cells.mp hcell with ⟨hi1, hi2, hj1, hj2⟩
  have hout : (l.take (i - 1)).sum + (j - 1) + tailOutside (l.drop i) j = 3 := by omega
  by_cases hi_eq1 : i = 1
  · subst hi_eq1
    by_cases hj_eq1 : j = 1
    · subst hj_eq1
      -- Corner: impossible since tailOutside (l.drop 1) 1 is even!
      have hev := tailOutside_one_even (tl := l.drop 1) (fun a ha => hodd a (List.mem_of_mem_drop ha))
      simp only [Nat.sub_self, List.take_zero, List.sum_nil, Nat.zero_add] at hout
      omega
    · -- First row: i = 1, j ≥ 2
      have hj2' : 2 ≤ j := by omega
      simp only [Nat.sub_self, List.take_zero, List.sum_nil, Nat.zero_add] at hout
      cases l with
      | nil => simp at hi2; try omega
      | cons a tl =>
        simp only [List.drop_succ_cons, List.drop_zero] at hout
        simp only [List.sum_cons] at hsum
        have hpw_tl := (pairwise_ge_cons.mp hpw).2
        have hle_tl := (pairwise_ge_cons.mp hpw).1
        have hodd_tl : ∀ b ∈ tl, b % 2 = 1 := fun b hb => hodd b (List.mem_cons_of_mem a hb)
        have ha_odd := hodd a (by simp)
        have hlen_le := tailOutside_ge_length hodd_tl hj2'
        have hj_le4 : j ≤ 4 := by omega
        obtain rfl | rfl | rfl : j = 2 ∨ j = 3 ∨ j = 4 := by omega
        · -- j = 2: tailOutside tl 2 = 2, tl.length ≤ 2
          have hto : tailOutside tl 2 = 2 := by omega
          cases tl with
          | nil => simp [tailOutside] at hto
          | cons b tl2 =>
            cases tl2 with
            | nil =>
              have hb_odd := hodd_tl b (by simp)
              simp only [tailOutside, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hto
              have hb3 : b = 3 := by split_ifs at hto <;> omega
              subst hb3
              simp only [List.sum_cons, List.sum_nil] at hsum
              have ha_eq : a = n - 3 := by omega
              subst a
              have hpar : ¬ n % 2 = 1 := by omega
              unfold explicitC3; simp [hpar]
            | cons c tl3 =>
              cases tl3 with
              | nil =>
                have hb_odd := hodd_tl b (by simp)
                have hc_odd := hodd_tl c (by simp)
                simp only [tailOutside, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hto
                have hb1 : b = 1 := by split_ifs at hto <;> omega
                have hc1 : c = 1 := by split_ifs at hto <;> omega
                subst hb1; subst hc1
                simp only [List.sum_cons, List.sum_nil] at hsum
                have ha_eq : a = n - 2 := by omega
                subst a
                have hpar : n % 2 = 1 := by omega
                unfold explicitC3; simp [hpar]
              | cons d tl4 =>
                simp at hlen_le; omega
        · -- j = 3: tailOutside tl 3 = 1, tl.length ≤ 1
          have hto : tailOutside tl 3 = 1 := by omega
          cases tl with
          | nil => simp [tailOutside] at hto
          | cons b tl2 =>
            cases tl2 with
            | nil =>
              have hb_odd := hodd_tl b (by simp)
              simp only [tailOutside, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hto
              have hb1 : b = 1 := by split_ifs at hto <;> omega
              subst hb1
              simp only [List.sum_cons, List.sum_nil] at hsum
              have ha_eq : a = n - 1 := by omega
              subst a
              have hpar : ¬ n % 2 = 1 := by omega
              unfold explicitC3; simp [hpar]
            | cons c tl3 =>
              simp at hlen_le; omega
        · -- j = 4: tailOutside tl 4 = 0, tl = []
          have hto : tailOutside tl 4 = 0 := by omega
          cases tl with
          | nil =>
            simp only [List.sum_nil] at hsum
            have ha_eq : a = n := by omega
            subst a
            have hpar : n % 2 = 1 := by omega
            unfold explicitC3; simp [hpar]
          | cons b tl2 =>
            simp at hlen_le; omega
  · -- i ≥ 2
    have hi2' : 2 ≤ i := by omega
    by_cases hj_eq1 : j = 1
    · subst hj_eq1
      -- First column: i ≥ 2, j = 1
      have hev := tailOutside_one_even (tl := l.drop i) (fun a ha => hodd a (List.mem_of_mem_drop ha))
      have htake_pos : 1 ≤ (l.take (i - 1)).sum := by
        cases l with
        | nil => simp at hi2; try omega
        | cons a tl =>
          have ha_odd := hodd a (by simp)
          cases hm : i - 1 with
          | zero => omega
          | succ m => simp [List.take_succ_cons]; omega
      -- tailOutside (l.drop i) 1 is even, ≤ 2; if it were 2, take sum would be 1 => a = 1 => all parts 1 => tailOutside = 0!
      have hto0 : tailOutside (l.drop i) 1 = 0 := by
        by_contra hne
        have hto2 : tailOutside (l.drop i) 1 = 2 := by omega
        have hts1 : (l.take (i - 1)).sum = 1 := by omega
        cases l with
        | nil => simp at hi2; try omega
        | cons a tl =>
          have ha_odd := hodd a (by simp)
          have ha1 : a = 1 := by
            cases hm : i - 1 with
            | zero => omega
            | succ m =>
              rw [hm] at hts1
              simp only [List.take_succ_cons, List.sum_cons] at hts1
              omega
          subst ha1
          have hle := (pairwise_ge_cons.mp hpw).1
          have hall1 : ∀ b ∈ (1 :: tl).drop i, b = 1 := fun b hb => by
            have hmem := List.mem_of_mem_drop hb
            rcases List.mem_cons.mp hmem with rfl | h'
            · rfl
            · have := hle b h'; have := hodd b hmem; omega
          have hz := (tailOutside_one_eq_zero_iff (fun b hb => hodd b (List.mem_of_mem_drop hb))).mpr hall1
          omega
      have htake3 : (l.take (i - 1)).sum = 3 := by omega
      have hdrop1 : ∀ b ∈ l.drop i, b = 1 :=
        (tailOutside_one_eq_zero_iff (fun b hb => hodd b (List.mem_of_mem_drop hb))).mp hto0
      have hdrop_eq : l.drop i = List.replicate (l.drop i).length 1 := eq_replicate_one_of_forall hdrop1
      have htlen : (l.take (i - 1)).length = i - 1 := by rw [List.length_take]; omega
      have hti_le3 : i - 1 ≤ 3 := by
        have h1 : (l.take (i - 1)).length ≤ (l.take (i - 1)).sum := by
          have hall : ∀ b ∈ l.take (i - 1), 1 ≤ b := fun b hb => by
            have := hodd b (List.mem_of_mem_take hb); omega
          suffices ∀ xs : List Nat, (∀ b ∈ xs, 1 ≤ b) → xs.length ≤ xs.sum from this _ hall
          intro xs; induction xs with
          | nil => intro _; simp
          | cons b bs ih =>
            intro h
            simp only [List.length_cons, List.sum_cons]
            have := h b (by simp)
            have := ih (fun c hc => h c (List.mem_cons_of_mem b hc))
            omega
        omega
      have hi_le4 : i ≤ 4 := by omega
      obtain rfl | rfl | rfl : i = 2 ∨ i = 3 ∨ i = 4 := by omega
      · -- i = 2: l.take 1 = [3], so l = 3 :: b :: replicate m 1 with b ∈ {1, 3}
        cases l with
        | nil => simp at hi2; try omega
        | cons a tl =>
          cases tl with
          | nil => simp at hi2; try omega
          | cons b tl2 =>
            simp only [Nat.sub_self, List.take_succ_cons, List.take_zero, List.sum_cons,
              List.sum_nil, Nat.add_zero] at htake3
            subst htake3
            simp only [List.drop_succ_cons, List.drop_zero] at hdrop_eq hdrop1
            have hb_odd := hodd b (by simp)
            have hb_le3 : b ≤ 3 := (pairwise_ge_cons.mp hpw).1 b (by simp)
            have hsum_eq : 3 + b + tl2.length = n := by
              rw [hdrop_eq] at hsum
              simp only [List.sum_cons, sum_replicate_one] at hsum; omega
            have hb13 : b = 1 ∨ b = 3 := by omega
            rcases hb13 with rfl | rfl
            · have htl2 : tl2 = List.replicate (n - 4) 1 := by
                rw [hdrop_eq]; congr 1; omega
              have hl_eq : 3 :: 1 :: tl2 = 3 :: List.replicate (n - 3) 1 := by
                rw [htl2, show n - 3 = (n - 4) + 1 by omega, List.replicate_succ]
              rw [hl_eq]
              unfold explicitC3; simp
            · have htl2 : tl2 = List.replicate (n - 6) 1 := by
                rw [hdrop_eq]; congr 1; omega
              rw [htl2]
              unfold explicitC3; simp
      · -- i = 3: two odd numbers cannot sum to 3!
        cases l with
        | nil => simp at hi2; try omega
        | cons a tl =>
          cases tl with
          | nil => simp at hi2; try omega
          | cons b tl2 =>
            have ha_odd := hodd a (by simp)
            have hb_odd := hodd b (by simp)
            simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil] at htake3
            omega
      · -- i = 4: three odd numbers summing to 3 => [1, 1, 1], so all parts are 1 => l = replicate n 1
        cases l with
        | nil => simp at hi2; try omega
        | cons a tl =>
          cases tl with
          | nil => simp at hi2; try omega
          | cons b tl2 =>
            cases tl2 with
            | nil => simp at hi2; try omega
            | cons c tl3 =>
              have ha_odd := hodd a (by simp)
              have hb_odd := hodd b (by simp)
              have hc_odd := hodd c (by simp)
              simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil] at htake3
              have ha1 : a = 1 := by omega
              subst ha1
              have hle := (pairwise_ge_cons.mp hpw).1
              have hall1 : ∀ d ∈ (1 :: b :: c :: tl3), d = 1 := fun d hd => by
                rcases List.mem_cons.mp hd with rfl | hd'
                · rfl
                · have := hle d hd'; have := hodd d hd; omega
              have hl_eq : 1 :: b :: c :: tl3 = List.replicate n 1 := by
                have heq := eq_replicate_one_of_forall hall1
                have hlen : (1 :: b :: c :: tl3).length = n := by
                  have hs := congrArg List.sum heq
                  rw [sum_replicate_one, hsum] at hs
                  exact hs.symm
                rw [heq, hlen]
              rw [hl_eq]
              unfold explicitC3; simp
    · -- Interior: i ≥ 2, j ≥ 2 => outside ≥ 4, contradiction!
      have hge4 := interior_outside_ge_four hpw hodd hcell hi2' (by omega)
      omega

theorem b_c3_eq_five {n : Nat} (hn : 6 ≤ n) : b (n - 3) n = 5 := by
  rw [← length_marked, ← length_explicitC3 n]
  exact nodup_length_eq_of_mem_iff (nodup_marked (n - 3) n) (nodup_explicitC3 hn)
    (fun x => ⟨mem_explicitC3_of_mem_marked hn, mem_marked_of_mem_explicitC3 hn⟩)

/-- Explicit list of the `n / 2` marked cells with hook `n - 2` (for `n ≥ 6`). -/
def explicitC2 (n : Nat) : List (List Nat × (Nat × Nat)) :=
  (List.replicate n 1, (3, 1)) ::
  (if n % 2 = 1 then ([n], (1, 3)) else ([n - 1, 1], (1, 2))) ::
  (List.range ((n - 4) / 2)).map (fun t =>
    ((2 * t + 3) :: 3 :: List.replicate (n - 2 * t - 6) 1, (1, 1)))

lemma length_explicitC2 {n : Nat} (hn : 6 ≤ n) : (explicitC2 n).length = n / 2 := by
  unfold explicitC2
  simp only [List.length_cons, List.length_map, List.length_range]
  omega

lemma nodup_explicitC2 {n : Nat} (hn : 6 ≤ n) : (explicitC2 n).Nodup := by
  unfold explicitC2
  rw [List.nodup_cons, List.nodup_cons]
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.mem_map, List.mem_range, not_or]
    constructor
    · split_ifs <;> intro h <;> have h1 := congrArg (fun x => x.2.1) h <;> simp at h1
    · rintro ⟨t, _, h⟩
      have h1 := congrArg (fun x => x.2.1) h; simp at h1
  · simp only [List.mem_map, List.mem_range]
    rintro ⟨t, _, h⟩
    split_ifs at h <;> have h1 := congrArg (fun x => x.2.2) h <;> simp at h1
  · refine (List.nodup_range).map ?_
    intro t₁ t₂ h
    have h1 := congrArg (fun x => x.1.headD 0) h
    simp at h1
    omega

lemma mem_marked_of_mem_explicitC2 {n : Nat} (hn : 6 ≤ n) {x : List Nat × (Nat × Nat)}
    (hx : x ∈ explicitC2 n) : x ∈ marked (n - 2) n := by
  rcases x with ⟨l, i, j⟩
  rw [mem_marked]
  unfold explicitC2 at hx
  simp only [List.mem_cons, List.mem_map, List.mem_range, Prod.mk.injEq] at hx
  rcases hx with ⟨rfl, rfl, rfl⟩ | hx1 | ⟨t, ht, rfl, rfl, rfl⟩
  · -- (replicate n 1, (3, 1))
    refine ⟨isOddPart_replicate_one n, ?_, ?_⟩
    · rw [mem_cells]
      have hg : (List.replicate n 1).getD 2 0 = 1 := by
        rw [getD_eq_getElem (by simp; omega)]; simp
      rw [hg]; simp; omega
    · unfold hook
      have hg : (List.replicate n 1).getD 2 0 = 1 := by
        rw [getD_eq_getElem (by simp; omega)]; simp
      rw [hg, conj_replicate_one]; simp; omega
  · -- first row
    split_ifs at hx1 with hpar
    · rcases hx1 with ⟨rfl, rfl, rfl⟩
      refine ⟨⟨by simp, fun a ha => by simp at ha; subst ha; exact hpar, by simp⟩, ?_, ?_⟩
      · rw [mem_cells]; simp; omega
      · unfold hook conj; simp [show decide (3 ≤ n) = true by simp; omega]; omega
    · rcases hx1 with ⟨rfl, rfl, rfl⟩
      refine ⟨isOddPart_cons_replicate (a := n - 1) (n := n) (by omega) (by omega) |> fun h => by
          simpa [show n - (n - 1) = 1 by omega] using h, ?_, ?_⟩
      · rw [mem_cells]; simp; omega
      · unfold hook conj; simp [show decide (2 ≤ n - 1) = true by simp; omega]; omega
  · -- corner: ((2t + 3) :: 3 :: replicate (n - 2t - 6) 1, (1, 1))
    have h2t : 2 * t + 6 ≤ n := by omega
    refine ⟨isOddPart_two_replicate (a := 2 * t + 3) (b := 3) (n := n)
        (by omega) (by decide) (by omega) (by omega) |> fun h => by
          simpa [show n - (2 * t + 3) - 3 = n - 2 * t - 6 by omega] using h, ?_, ?_⟩
    · rw [mem_cells]; simp
    · unfold hook
      rw [conj_cons, conj_cons, conj_replicate_one]
      simp; omega

lemma mem_explicitC2_of_mem_marked {n : Nat} (hn : 6 ≤ n) {x : List Nat × (Nat × Nat)}
    (hx : x ∈ marked (n - 2) n) : x ∈ explicitC2 n := by
  rcases x with ⟨l, i, j⟩
  rcases mem_marked.mp hx with ⟨⟨hpw, hodd, hsum⟩, hcell, hhook⟩
  have hid := outside_cell_identity hpw hcell
  rcases mem_cells.mp hcell with ⟨hi1, hi2, hj1, hj2⟩
  have hout : (l.take (i - 1)).sum + (j - 1) + tailOutside (l.drop i) j = 2 := by omega
  by_cases hi_eq1 : i = 1
  · subst hi_eq1
    by_cases hj_eq1 : j = 1
    · subst hj_eq1
      -- Corner: tailOutside (l.drop 1) 1 = 2
      simp only [Nat.sub_self, List.take_zero, List.sum_nil, Nat.zero_add] at hout
      cases l with
      | nil => simp at hi2; try omega
      | cons a tl =>
        simp only [List.drop_succ_cons, List.drop_zero] at hout
        simp only [List.sum_cons] at hsum
        have hpw_tl := (pairwise_ge_cons.mp hpw).2
        have hle_tl := (pairwise_ge_cons.mp hpw).1
        have hodd_tl : ∀ b ∈ tl, b % 2 = 1 := fun b hb => hodd b (List.mem_cons_of_mem a hb)
        obtain ⟨m, htl⟩ := tailOutside_one_eq_two hpw_tl hodd_tl hout
        subst htl
        have ha_odd := hodd a (by simp)
        have ha_ge3 : 3 ≤ a := hle_tl 3 (by simp)
        simp only [List.sum_cons, sum_replicate_one] at hsum
        have hm_eq : m = n - a - 3 := by omega
        subst hm_eq
        unfold explicitC2
        simp only [List.mem_cons, List.mem_map, List.mem_range]
        right; right
        refine ⟨(a - 3) / 2, by omega, ?_⟩
        have h2t : 2 * ((a - 3) / 2) + 3 = a := by omega
        have hsub : n - 2 * ((a - 3) / 2) - 6 = n - a - 3 := by omega
        rw [h2t, hsub]
    · -- First row: i = 1, j ≥ 2
      have hj2' : 2 ≤ j := by omega
      simp only [Nat.sub_self, List.take_zero, List.sum_nil, Nat.zero_add] at hout
      cases l with
      | nil => simp at hi2; try omega
      | cons a tl =>
        simp only [List.drop_succ_cons, List.drop_zero] at hout
        simp only [List.sum_cons] at hsum
        have hodd_tl : ∀ b ∈ tl, b % 2 = 1 := fun b hb => hodd b (List.mem_cons_of_mem a hb)
        have ha_odd := hodd a (by simp)
        have hlen_le := tailOutside_ge_length hodd_tl hj2'
        have hj_le3 : j ≤ 3 := by omega
        obtain rfl | rfl : j = 2 ∨ j = 3 := by omega
        · -- j = 2: tailOutside tl 2 = 1 => tl = [1]
          have hto : tailOutside tl 2 = 1 := by omega
          cases tl with
          | nil => simp [tailOutside] at hto
          | cons b tl2 =>
            cases tl2 with
            | nil =>
              have hb_odd := hodd_tl b (by simp)
              simp only [tailOutside, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hto
              have hb1 : b = 1 := by split_ifs at hto <;> omega
              subst hb1
              simp only [List.sum_cons, List.sum_nil] at hsum
              have ha_eq : a = n - 1 := by omega
              subst a
              have hpar : ¬ n % 2 = 1 := by omega
              unfold explicitC2; simp [hpar]
            | cons c tl3 =>
              simp at hlen_le; omega
        · -- j = 3: tailOutside tl 3 = 0 => tl = []
          have hto : tailOutside tl 3 = 0 := by omega
          cases tl with
          | nil =>
            simp only [List.sum_nil] at hsum
            have ha_eq : a = n := by omega
            subst a
            have hpar : n % 2 = 1 := by omega
            unfold explicitC2; simp [hpar]
          | cons b tl2 =>
            simp at hlen_le; omega
  · -- i ≥ 2
    have hi2' : 2 ≤ i := by omega
    by_cases hj_eq1 : j = 1
    · subst hj_eq1
      have htake_pos : 1 ≤ (l.take (i - 1)).sum := by
        cases l with
        | nil => simp at hi2; try omega
        | cons a tl =>
          have ha_odd := hodd a (by simp)
          cases hm : i - 1 with
          | zero => omega
          | succ m => simp [List.take_succ_cons]; omega
      have hev := tailOutside_one_even (tl := l.drop i) (fun a ha => hodd a (List.mem_of_mem_drop ha))
      have hto0 : tailOutside (l.drop i) 1 = 0 := by omega
      have htake2 : (l.take (i - 1)).sum = 2 := by omega
      cases l with
      | nil => simp at hi2; try omega
      | cons a tl =>
        cases tl with
        | nil => simp at hi2; try omega
        | cons b tl2 =>
          have ha_odd := hodd a (by simp)
          have hb_odd := hodd b (by simp)
          have hi3 : i = 3 := by
            by_contra hne
            by_cases hi2_eq : i = 2
            · subst hi2_eq
              simp only [Nat.reduceSub, List.take_succ_cons, List.take_zero, List.sum_cons,
                List.sum_nil, Nat.add_zero] at htake2
              omega
            · have hi4 : 4 ≤ i := by omega
              cases tl2 with
              | nil => simp at hi2; try omega
              | cons c tl3 =>
                have hc_odd := hodd c (by simp)
                cases hm : i - 4 with
                | zero =>
                  have heq3 : i - 1 = 3 := by omega
                  rw [heq3] at htake2
                  simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil] at htake2
                  omega
                | succ m =>
                  have heq3 : i - 1 = m + 4 := by omega
                  rw [heq3] at htake2
                  simp only [List.take_succ_cons, List.sum_cons] at htake2
                  omega
          subst hi3
          simp only [Nat.reduceSub, List.take_succ_cons, List.take_zero, List.sum_cons,
            List.sum_nil, Nat.add_zero] at htake2
          have ha1 : a = 1 := by omega
          subst ha1
          have hle := (pairwise_ge_cons.mp hpw).1
          have hall1 : ∀ d ∈ (1 :: b :: tl2), d = 1 := fun d hd => by
            rcases List.mem_cons.mp hd with rfl | hd'
            · rfl
            · have := hle d hd'; have := hodd d hd; omega
          have hl_eq : 1 :: b :: tl2 = List.replicate n 1 := by
            have heq := eq_replicate_one_of_forall hall1
            have hlen : (1 :: b :: tl2).length = n := by
              have hs := congrArg List.sum heq
              rw [sum_replicate_one, hsum] at hs
              exact hs.symm
            rw [heq, hlen]
          rw [hl_eq]
          unfold explicitC2; simp
    · have hge4 := interior_outside_ge_four hpw hodd hcell hi2' (by omega)
      omega

theorem b_c2_eq_half {n : Nat} (hn : 6 ≤ n) : b (n - 2) n = n / 2 := by
  rw [← length_marked, ← length_explicitC2 hn]
  exact nodup_length_eq_of_mem_iff (nodup_marked (n - 2) n) (nodup_explicitC2 hn)
    (fun x => ⟨mem_explicitC2_of_mem_marked hn, mem_marked_of_mem_explicitC2 hn⟩)

/-! ## Section 6: Proofs of Theorems (i), (ii), (iii) -/

theorem witness_proof : b 10 13 = 5 ∧ b 11 13 = 6 := by
  decide +kernel

theorem line_proof (k : Nat) (hk : 3 ≤ k) :
    b k (k + 3) = 5 ∧ b (k + 1) (k + 3) = (k + 3) / 2 := by
  have h1 := b_c3_eq_five (n := k + 3) (by omega)
  have h2 := b_c2_eq_half (n := k + 3) (by omega)
  simp only [Nat.add_sub_cancel] at h1
  simpa [show k + 3 - 2 = k + 1 by omega] using And.intro h1 h2

theorem fails_at_line_proof (k : Nat) (he : k % 2 = 0) (hk : 10 ≤ k) :
    b k (k + 3) < b (k + 1) (k + 3) := by
  obtain ⟨h1, h2⟩ := line_proof k (by omega)
  omega

theorem conjecture17_false_proof : ¬ Conjecture17 := by
  intro h
  have h13 : b 11 13 ≤ b 10 13 := h 10 13 (by decide) (by decide) (by decide)
  obtain ⟨h5, h6⟩ := witness_proof
  omega

private theorem least_finite_check :
    [8, 10, 12].all (fun k => (List.range 13).all (fun n => n == k + 1 || b (k + 1) n ≤ b k n)) = true := by
  decide +kernel

theorem least_failure_proof (k n : Nat) (he : k % 2 = 0) (hk : 8 ≤ k) (hn : n ≠ k + 1)
    (hfail : b k n < b (k + 1) n) : 13 ≤ n := by
  by_contra hlt
  have hn12 : n < 13 := by omega
  by_cases hk14 : 14 ≤ k
  · have h0 := b_eq_zero_of_lt (H := k + 1) (n := n) (by omega)
    omega
  · have hk_mem : k ∈ ([8, 10, 12] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    have h1 := List.all_eq_true.mp least_finite_check k hk_mem
    have h2 := List.all_eq_true.mp h1 n (List.mem_range.mpr hn12)
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
    rcases h2 with hEq | hLe
    · exact hn hEq
    · omega

end OddPartHooksQuZangConjectureFails.Core
