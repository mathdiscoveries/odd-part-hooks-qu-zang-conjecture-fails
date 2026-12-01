/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.CompBList

/-!
# Conjugation of partitions (Companion B, corner closed forms)

`conjP ν` is the conjugate partition `ν'_k = #{i : ν_i ≥ k}` (`1 ≤ k ≤ ν₁`), written with the
column count `conj` of `Defs`. It maps `allParts s` to itself and is an involution, so
`Σ_{ν ⊢ s} ν₁ = Σ_{ν ⊢ s} ℓ(ν) = T(s)` (`sum_headD_eq_Tcount`).

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.CompB

open OddPartHooksQuZangConjectureFails
open OddPartHooksQuZangConjectureFails.Core

/-- The conjugate partition `ν'_k = #{i : ν_i ≥ k}`, `1 ≤ k ≤ ν₁`. -/
def conjP (ν : List Nat) : List Nat := (List.range (ν.headD 0)).map (fun k => conj ν (k + 1))

theorem length_conjP (ν : List Nat) : (conjP ν).length = ν.headD 0 := by
  simp [conjP]

theorem conj_eq_zero {l : List Nat} {j : Nat} (h : ∀ x ∈ l, x < j) : conj l j = 0 := by
  unfold conj
  rw [List.filter_eq_nil_iff.mpr (fun x hx => by have := h x hx; simp only [decide_eq_true_eq]; omega)]
  rfl

theorem conj_anti (l : List Nat) {j j' : Nat} (h : j ≤ j') : conj l j' ≤ conj l j := by
  induction l with
  | nil => simp [conj]
  | cons a l ih =>
    rw [conj_cons, conj_cons]
    split_ifs <;> omega

theorem conj_one {l : List Nat} (h : ∀ x ∈ l, 1 ≤ x) : conj l 1 = l.length := by
  unfold conj
  rw [List.filter_eq_self.mpr (fun x hx => by simpa using h x hx)]

/-- For a weakly decreasing `l` and `i < ℓ(l)`: `i + 1 ≤ λ'_j ↔ j ≤ λ_{i+1}`. -/
theorem conj_ge_iff {l : List Nat} (hpw : l.Pairwise (· ≥ ·)) {i j : Nat} (hi : i < l.length) :
    i + 1 ≤ conj l j ↔ j ≤ l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    rcases pairwise_ge_cons.mp hpw with ⟨hle, hpw'⟩
    rw [conj_cons]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      by_cases hja : j ≤ a
      · simp only [hja, ↓reduceIte, iff_true]
        omega
      · have h0 : conj l j = 0 := conj_eq_zero (fun x hx => by have := hle x hx; omega)
        simp only [hja, ↓reduceIte, h0, iff_false]
        omega
    | succ i =>
      simp only [List.getElem_cons_succ]
      have hi' : i < l.length := by simp only [List.length_cons] at hi; omega
      have ih' := ih hpw' hi'
      by_cases hja : j ≤ a
      · simp only [hja, ↓reduceIte]
        constructor
        · intro h; exact ih'.mp (by omega)
        · intro h; have := ih'.mpr h; omega
      · have h0 : conj l j = 0 := conj_eq_zero (fun x hx => by have := hle x hx; omega)
        have hli : l[i] ≤ a := hle _ (List.getElem_mem _)
        simp only [hja, ↓reduceIte, h0]
        constructor
        · intro h; omega
        · intro h; omega

theorem sum_range_ite (a n : Nat) :
    ((List.range n).map (fun k => if k + 1 ≤ a then 1 else 0)).sum = min a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    split_ifs <;> omega

theorem sum_range_conj (ν : List Nat) (n : Nat) :
    ((List.range n).map (fun k => conj ν (k + 1))).sum = (ν.map (fun x => min x n)).sum := by
  induction ν with
  | nil => simp [conj]
  | cons a l ih =>
    have h : ∀ k, conj (a :: l) (k + 1) = (if k + 1 ≤ a then 1 else 0) + conj l (k + 1) :=
      fun k => conj_cons a l (k + 1)
    simp only [h, List.sum_map_add, ih, sum_range_ite, List.map_cons, List.sum_cons]

theorem sum_conjP {ν : List Nat} (hpw : ν.Pairwise (· ≥ ·)) : (conjP ν).sum = ν.sum := by
  unfold conjP
  rw [sum_range_conj]
  conv_rhs => rw [← List.map_id ν]
  congr 1
  apply List.map_congr_left
  intro x hx
  have := le_headD_of_mem hpw hx
  simp only [id]
  omega

theorem pairwise_conjP (ν : List Nat) : (conjP ν).Pairwise (· ≥ ·) := by
  unfold conjP
  exact List.pairwise_lt_range.map _ (fun a b h => conj_anti ν (by omega))

theorem pos_conjP {ν : List Nat} (hpw : ν.Pairwise (· ≥ ·)) : ∀ x ∈ conjP ν, 1 ≤ x := by
  intro x hx
  unfold conjP at hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range] at hk
  cases ν with
  | nil => simp at hk
  | cons a l =>
    simp only [List.headD_cons] at hk
    have := (conj_ge_iff hpw (i := 0) (j := k + 1) (by simp)).mpr (by simp only [List.getElem_cons_zero]; omega)
    omega

theorem conjP_mem {ν : List Nat} {s : Nat} (h : ν ∈ allParts s) : conjP ν ∈ allParts s := by
  rcases mem_allParts.mp h with ⟨hpw, _, hsum⟩
  exact mem_allParts.mpr ⟨pairwise_conjP ν, pos_conjP hpw, by rw [sum_conjP hpw, hsum]⟩

theorem length_filter_range (a b : Nat) :
    ((List.range a).filter (fun k => decide (k + 1 ≤ b))).length = min a b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : a + 1 ≤ b <;> simp [h] <;> omega

theorem conj_conjP (ν : List Nat) (j : Nat) :
    conj (conjP ν) j =
      ((List.range (ν.headD 0)).filter (fun k => decide (j ≤ conj ν (k + 1)))).length := by
  unfold conjP conj
  rw [List.filter_map, List.length_map]
  rfl

theorem getElem_conjP (ν : List Nat) (i : Nat) (h : i < (conjP ν).length) :
    (conjP ν)[i] = conj ν (i + 1) := by
  simp [conjP]

theorem conjP_conjP {ν : List Nat} (hpw : ν.Pairwise (· ≥ ·)) (hpos : ∀ x ∈ ν, 1 ≤ x) :
    conjP (conjP ν) = ν := by
  have hhead : (conjP ν).headD 0 = ν.length := by
    cases ν with
    | nil => simp [conjP]
    | cons a l =>
      have ha : 1 ≤ a := hpos a (by simp)
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      unfold conjP
      simp only [List.headD_cons, List.range_succ_eq_map, List.map_cons]
      exact conj_one hpos
  apply List.ext_getElem
  · rw [length_conjP, hhead]
  · intro i h1 h2
    have hmap : (conjP (conjP ν))[i]'h1 = conj (conjP ν) (i + 1) := getElem_conjP _ i h1
    rw [hmap, conj_conjP]
    have hcongr : (List.range (ν.headD 0)).filter (fun k => decide (i + 1 ≤ conj ν (k + 1))) =
        (List.range (ν.headD 0)).filter (fun k => decide (k + 1 ≤ ν[i])) :=
      List.filter_congr (fun k _ => decide_eq_decide.mpr (conj_ge_iff hpw h2))
    rw [hcongr, length_filter_range]
    have := le_headD_of_mem hpw (List.getElem_mem h2)
    omega

/-- `Σ_{ν ⊢ s} ν₁ = T(s)` by conjugation. -/
theorem sum_headD_eq_Tcount (s : Nat) :
    ((allParts s).map (fun ν => ν.headD 0)).sum = Tcount s := by
  have hinv : ∀ ν ∈ allParts s, conjP (conjP ν) = ν := fun ν hν =>
    conjP_conjP (mem_allParts.mp hν).1 (mem_allParts.mp hν).2.1
  have hnd : ((allParts s).map conjP).Nodup :=
    (nodup_allParts s).map_on (fun x hx y hy hxy => by rw [← hinv x hx, ← hinv y hy, hxy])
  have hperm : ((allParts s).map conjP).Perm (allParts s) :=
    (List.perm_ext_iff_of_nodup hnd (nodup_allParts s)).mpr (fun μ =>
      ⟨fun h => by obtain ⟨ν, hν, rfl⟩ := List.mem_map.mp h; exact conjP_mem hν,
       fun h => List.mem_map.mpr ⟨conjP μ, conjP_mem h, hinv μ h⟩⟩)
  unfold Tcount
  rw [← (hperm.map List.length).sum_eq, List.map_map]
  congr 1
  apply List.map_congr_left
  intro ν _
  simp [length_conjP]

end OddPartHooksQuZangConjectureFails.CompB
