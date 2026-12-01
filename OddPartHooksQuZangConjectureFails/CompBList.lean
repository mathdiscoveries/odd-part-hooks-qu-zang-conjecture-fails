/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.CompBDefs
public import OddPartHooksQuZangConjectureFails.Series

/-!
# List helpers for the fixed-complement decomposition (Companion B)

Generic facts used by the bijective proofs of Companion B:

- membership and `Nodup` for `allParts`;
- counting by an explicit bijection between two duplicate-free lists (`length_eq_of_bij`);
- `Nodup` of a `flatMap` whose blocks are tagged by their index;
- splitting a weakly decreasing list into its large parts and a run of a small constant;
- elementary sum, `headD` and `Pairwise` bounds for partitions.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.CompB

open OddPartHooksQuZangConjectureFails
open OddPartHooksQuZangConjectureFails.Core
open OddPartHooksQuZangConjectureFails.Series

/-! ## `allParts` -/

theorem partsGen_eq_partsList : partsGen = partsList (fun _ => true) := by
  funext f n m
  induction f generalizing n m with
  | zero => cases n <;> rfl
  | succ f ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [partsGen, partsList, ih, List.filter_true]

theorem mem_allParts {s : Nat} {l : List Nat} :
    l ∈ allParts s ↔ l.Pairwise (· ≥ ·) ∧ (∀ a ∈ l, 1 ≤ a) ∧ l.sum = s := by
  unfold allParts
  rw [partsGen_eq_partsList, mem_partsList_top]
  simp only [and_true]

theorem nodup_allParts (s : Nat) : (allParts s).Nodup := by
  unfold allParts
  rw [partsGen_eq_partsList]
  exact nodup_partsList _ _ _ _

/-! ## Counting by explicit bijections -/

/-- Two duplicate-free lists have equal length when explicit maps in both directions are
mutually inverse on them. -/
theorem length_eq_of_bij {α β : Type} {l₁ : List α} {l₂ : List β} (f : α → β) (g : β → α)
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hf : ∀ a ∈ l₁, f a ∈ l₂) (hg : ∀ b ∈ l₂, g b ∈ l₁)
    (hgf : ∀ a ∈ l₁, g (f a) = a) (hfg : ∀ b ∈ l₂, f (g b) = b) :
    l₁.length = l₂.length := by
  have hmap : (l₁.map f).Nodup :=
    h₁.map_on (fun x hx y hy hxy => by rw [← hgf x hx, ← hgf y hy, hxy])
  have h := nodup_length_eq_of_mem_iff hmap h₂ (fun b => by
    constructor
    · intro hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact hf a ha
    · intro hb
      exact List.mem_map.mpr ⟨g b, hg b hb, hfg b hb⟩)
  simpa using h

/-- `Nodup` of a `flatMap` whose blocks are recognised by a tag function. -/
theorem nodup_flatMap_of_tag {α β : Type} {l : List α} {f : α → List β} (g : β → α)
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup) (hg : ∀ a ∈ l, ∀ b ∈ f a, g b = a) :
    (l.flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨hf, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ hl
  intro a₁ a₂ h₁ h₂ hne b hb₁ hb₂
  exact hne ((hg a₁ h₁ b hb₁).symm.trans (hg a₂ h₂ b hb₂))

/-- A list with no element satisfying `p` has an empty filter. -/
theorem length_filter_eq_zero {α : Type} {l : List α} {p : α → Bool}
    (h : ∀ x ∈ l, p x = false) : (l.filter p).length = 0 := by
  rw [List.filter_eq_nil_iff.mpr (fun x hx => by simp [h x hx])]
  rfl

/-- The sum of a `0/1` indicator is the length of the filter. -/
theorem sum_map_ite_eq_length_filter {α : Type} (l : List α) (p : α → Bool) :
    (l.map (fun x => if p x = true then (1 : Int) else 0)).sum = ((l.filter p).length : Int) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    cases p a
    · simp
    · simp
      omega

/-! ## Weakly decreasing lists -/

theorem le_headD_of_mem {l : List Nat} (hpw : l.Pairwise (· ≥ ·)) {x : Nat} (hx : x ∈ l) :
    x ≤ l.headD 0 := by
  cases l with
  | nil => simp at hx
  | cons a t =>
    rcases List.mem_cons.mp hx with rfl | h
    · simp
    · simpa using (pairwise_ge_cons.mp hpw).1 x h

theorem headD_eq_zero_or_mem (l : List Nat) : l.headD 0 = 0 ∨ l.headD 0 ∈ l := by
  cases l with
  | nil => left; rfl
  | cons a t => right; simp

theorem pairwise_map_mono {l : List Nat} (hpw : l.Pairwise (· ≥ ·)) (f : Nat → Nat)
    (hf : ∀ x y, y ≤ x → f y ≤ f x) : (l.map f).Pairwise (· ≥ ·) :=
  hpw.map f (fun a b h => hf a b h)

theorem pairwise_append_replicate {X : List Nat} (hX : X.Pairwise (· ≥ ·)) {b : Nat}
    (hb : ∀ x ∈ X, b ≤ x) (k : Nat) : (X ++ List.replicate k b).Pairwise (· ≥ ·) := by
  rw [List.pairwise_append]
  refine ⟨hX, List.pairwise_replicate.mpr (Or.inr (Nat.le_refl b)), ?_⟩
  intro x hx y hy
  rw [List.eq_of_mem_replicate hy]
  exact hb x hx

/-- A weakly decreasing list whose entries are `b` or at least `t > b` is its large entries
followed by a run of `b`. -/
theorem eq_filter_append_replicate {b t : Nat} (hbt : b < t) {l : List Nat}
    (hpw : l.Pairwise (· ≥ ·)) (hall : ∀ x ∈ l, x = b ∨ t ≤ x) :
    l = l.filter (fun x => decide (t ≤ x)) ++
      List.replicate (l.length - (l.filter (fun x => decide (t ≤ x))).length) b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases pairwise_ge_cons.mp hpw with ⟨hle, hpw'⟩
    have ih' := ih hpw' (fun x hx => hall x (List.mem_cons_of_mem a hx))
    rcases hall a (by simp) with rfl | hta
    · have hrest : ∀ x ∈ l, x = a := fun x hx => by
        rcases hall x (List.mem_cons_of_mem _ hx) with h | h
        · exact h
        · have := hle x hx; omega
      have hf : l.filter (fun x => decide (t ≤ x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have := hrest x hx
        simp only [decide_eq_true_eq]
        omega
      have hnot : decide (t ≤ a) = false := by simp only [decide_eq_false_iff_not]; omega
      rw [List.filter_cons, ite_eq_right (by simp [hnot]), hf]
      simp only [List.length_nil, List.nil_append, Nat.sub_zero, List.length_cons,
        List.replicate_succ]
      congr 1
      exact List.eq_replicate_iff.mpr ⟨rfl, hrest⟩
    · have hyes : decide (t ≤ a) = true := by simp only [decide_eq_true_eq]; exact hta
      rw [List.filter_cons, ite_eq_left hyes]
      simp only [List.length_cons, List.cons_append]
      congr 1
      have hlen : (l.filter (fun x => decide (t ≤ x))).length ≤ l.length :=
        List.length_filter_le _ _
      rw [show l.length + 1 - ((l.filter (fun x => decide (t ≤ x))).length + 1) =
        l.length - (l.filter (fun x => decide (t ≤ x))).length by omega]
      exact ih'

theorem filter_append_replicate {b t : Nat} (hbt : b < t) {X : List Nat}
    (hX : ∀ x ∈ X, t ≤ x) (k : Nat) :
    (X ++ List.replicate k b).filter (fun x => decide (t ≤ x)) = X := by
  rw [List.filter_append, List.filter_eq_self.mpr (fun x hx => by simpa using hX x hx)]
  have h : (List.replicate k b).filter (fun x => decide (t ≤ x)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    rw [List.eq_of_mem_replicate hx]
    simp only [decide_eq_true_eq]
    omega
  rw [h, List.append_nil]

/-! ## Sums -/

theorem mul_length_le_sum {l : List Nat} {k : Nat} (h : ∀ x ∈ l, k ≤ x) :
    k * l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.length_cons, List.sum_cons, Nat.mul_succ]
    omega

theorem sum_map_add_const (l : List Nat) (k : Nat) :
    (l.map (· + k)).sum = l.sum + k * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.mul_succ]
    omega

theorem sum_map_sub_const {l : List Nat} {k : Nat} (h : ∀ x ∈ l, k ≤ x) :
    (l.map (· - k)).sum + k * l.length = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

theorem sum_map_two_mul_add_one (l : List Nat) :
    (l.map (fun x => 2 * x + 1)).sum = 2 * l.sum + l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
    omega

theorem sum_filter_add_sum_filter_not {l : List Nat} (p : Nat → Bool) :
    (l.filter p).sum + (l.filter (fun x => !p x)).sum = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, List.sum_cons]
    cases p a <;> simp <;> omega

/-- For a partition `ν` of `s`, `ν₁ + ℓ(ν) ≤ s + 1`. -/
theorem headD_add_length_le {ν : List Nat} {s : Nat} (h : ν ∈ allParts s) :
    ν.headD 0 + ν.length ≤ s + 1 := by
  rcases mem_allParts.mp h with ⟨_, hpos, hsum⟩
  cases ν with
  | nil => simp
  | cons a t =>
    have := mul_length_le_sum (l := t) (k := 1)
      (fun x hx => hpos x (List.mem_cons_of_mem a hx))
    simp only [List.sum_cons] at hsum
    simp only [List.headD_cons, List.length_cons]
    omega

/-- For a partition `ν` of `s`, `ν₁ ≤ s`. -/
theorem headD_le {ν : List Nat} {s : Nat} (h : ν ∈ allParts s) : ν.headD 0 ≤ s := by
  rcases mem_allParts.mp h with ⟨_, _, hsum⟩
  rcases headD_eq_zero_or_mem ν with h0 | hm
  · omega
  · rw [← hsum]; exact sum_ge_mem hm

end OddPartHooksQuZangConjectureFails.CompB
