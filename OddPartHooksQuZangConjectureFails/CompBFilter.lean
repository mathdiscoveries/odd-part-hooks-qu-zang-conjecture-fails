/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.CompBDecomp

/-!
# Realizability of the corner, first-column and first-row configurations (Companion B)

For `H ≥ max(c, 1)` every configuration counted by `Ccol c` and `Rrow (H % 2) c` is realizable, and
for even `c` the corner configurations are counted by `Plin H c`, so the filters of
`CompBDecomp.b_decomp` are trivial. At `H = c − 1` (`c ≥ 2`) the first row is still exact, the
first column loses exactly the configuration `(c − 1, [c], [])` (odd `c`), and the corner count
exceeds `Plin` by one (even `c`, from `ν = (c/2)`).

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.CompB

open OddPartHooksQuZangConjectureFails
open OddPartHooksQuZangConjectureFails.Core
open OddPartHooksQuZangConjectureFails.Series

/-! ## First column -/

theorem colOK_of_le {H c : Nat} (hc : c ≤ H) {y : Nat × List Nat × List Nat}
    (hy : y ∈ colList c) : colOK H y = true := by
  obtain ⟨a, U, V⟩ := y
  rw [mem_colList] at hy
  obtain ⟨-, -, hu1, -, -, -, -, hVall, hsum⟩ := hy
  have := mul_length_le_sum (k := 1) (fun x hx => (hVall x hx).1)
  simp only [colOK, decide_eq_true_eq]
  omega

theorem col_filter_of_le {H c : Nat} (hc : c ≤ H) :
    ((colList c).filter (colOK H)).length = Ccol c := by
  rw [List.filter_eq_self.mpr (fun y hy => colOK_of_le hc hy), length_colList]

theorem eq_singleton_of_sum {U : List Nat} {k : Nat} (hk : 1 ≤ k) (hU : ∀ x ∈ U, k ≤ x)
    (hsum : U.sum = k) : U = [k] := by
  cases U with
  | nil => simp at hsum; omega
  | cons u rest =>
    have hu := hU u (by simp)
    have := mul_length_le_sum (k := k) (fun x hx => hU x (List.mem_cons_of_mem u hx))
    simp only [List.sum_cons] at hsum
    have hrest : rest.length = 0 := by
      rcases Nat.eq_zero_or_pos rest.length with h | h
      · exact h
      · have : k * 1 ≤ k * rest.length := Nat.mul_le_mul_left k h
        omega
    rw [List.length_eq_zero_iff] at hrest
    subst hrest
    simp only [List.sum_nil] at hsum
    rw [show u = k by omega]

/-- At `H = c − 1` the only unrealizable first-column configuration is `(c − 1, [c], [])`. -/
theorem col_bad {c a : Nat} {U V : List Nat} (hy : (a, U, V) ∈ colList c)
    (hbad : ¬ a + 1 + V.length ≤ c - 1) : a = c - 1 ∧ U = [c] ∧ V = [] := by
  rw [mem_colList] at hy
  obtain ⟨-, hac, hu1, -, -, hUall, -, hVall, hsum⟩ := hy
  have hV2 := mul_length_le_sum (k := 2) (fun x hx => by have := hVall x hx; omega)
  have hVl : V.length = 0 := by omega
  have ha : a = c - 1 := by omega
  have hUs : U.sum = c := by omega
  rw [List.length_eq_zero_iff] at hVl
  refine ⟨ha, ?_, hVl⟩
  exact eq_singleton_of_sum (by omega) (fun x hx => by have := (hUall x hx).2.2; omega) hUs

theorem col_filter_sharp {c : Nat} (hc : 2 ≤ c) :
    (((colList c).filter (colOK (c - 1))).length : Int) =
      (Ccol c : Int) - (if c % 2 = 1 then 1 else 0) := by
  have hsplit := List.length_eq_length_filter_add (l := colList c) (colOK (c - 1))
  rw [length_colList] at hsplit
  have hbad : ((colList c).filter (fun y => !colOK (c - 1) y)).length =
      if c % 2 = 1 then 1 else 0 := by
    split_ifs with hodd
    · have h := nodup_length_eq_of_mem_iff
        ((nodup_colList c).filter (fun y => !colOK (c - 1) y))
        (List.nodup_singleton (c - 1, [c], [])) (fun y => by
          obtain ⟨a, U, V⟩ := y
          rw [List.mem_filter, List.mem_singleton]
          simp only [colOK, Bool.not_eq_true', decide_eq_false_iff_not, Prod.mk.injEq]
          constructor
          · rintro ⟨hy, hb⟩
            exact col_bad hy hb
          · rintro ⟨rfl, rfl, rfl⟩
            refine ⟨?_, by simp⟩
            rw [mem_colList]
            simp only [List.sum_cons, List.sum_nil, List.mem_cons, List.not_mem_nil,
              IsEmpty.forall_iff, implies_true, List.pairwise_singleton,
              List.Pairwise.nil, true_and, or_false, forall_eq]
            omega)
      simpa using h
    · apply length_filter_eq_zero
      intro y hy
      obtain ⟨a, U, V⟩ := y
      simp only [colOK, Bool.not_eq_false', decide_eq_true_eq]
      by_contra hb
      have h1 := col_bad hy hb
      have h2 := (mem_colList.mp hy).1
      omega
  split_ifs at hbad ⊢ <;> omega

/-! ## First row -/

theorem rowOK_of_le {H c : Nat} (hH : 1 ≤ H) (hc : c ≤ H + 1) {y : Nat × List Nat × List Nat}
    (hy : y ∈ rowList (H % 2) c) : rowOK H y = true := by
  obtain ⟨j, W, e⟩ := y
  rw [mem_rowList] at hy
  obtain ⟨hj1, hj2, hW, hWpw, hWall, hepw, heall, hpar, hsum⟩ := hy
  simp only [rowOK, decide_eq_true_eq]
  cases e with
  | nil =>
    simp only [List.length_nil, List.headD_nil]
    omega
  | cons e1 rest =>
    have he1 := heall e1 (by simp)
    simp only [List.sum_cons] at hsum
    simp only [List.length_cons, List.headD_cons] at hpar ⊢
    cases rest with
    | nil =>
      simp only [List.sum_nil, List.length_nil] at hsum hpar ⊢
      omega
    | cons e2 rest' =>
      have he2 := heall e2 (by simp)
      have hrest := mul_length_le_sum (k := 2) (l := e2 :: rest')
        (fun x hx => by have := heall x (List.mem_cons_of_mem e1 hx); omega)
      simp only [List.length_cons] at hrest hpar ⊢
      omega

theorem row_filter_of_le {H c : Nat} (hH : 1 ≤ H) (hc : c ≤ H + 1) :
    ((rowList (H % 2) c).filter (rowOK H)).length = Rrow (H % 2) c := by
  rw [List.filter_eq_self.mpr (fun y hy => rowOK_of_le hH hc hy), length_rowList]

/-! ## Corner -/

theorem cast_sum_map {α : Type} (l : List α) (f : α → Nat) :
    (((l.map f).sum : Nat) : Int) = (l.map (fun x => (f x : Int))).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem corner_eq_Plin {H c : Nat} (hc : c ≤ H) :
    ((cornerList H (c / 2)).length : Int) = Plin H c := by
  rw [length_cornerList, cast_sum_map]
  unfold Plin
  congr 1
  apply List.map_congr_left
  intro ν hν
  have h1 := headD_add_length_le hν
  have h2 := headD_le hν
  omega

theorem length_filter_length_one {s : Nat} (hs : 1 ≤ s) :
    ((allParts s).filter (fun ν => ν.length == 1)).length = 1 := by
  have h := nodup_length_eq_of_mem_iff
    ((nodup_allParts s).filter (fun ν : List Nat => ν.length == 1))
    (List.nodup_singleton [s]) (fun ν => by
      rw [List.mem_filter, List.mem_singleton, beq_iff_eq]
      constructor
      · rintro ⟨hν, hl⟩
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl
        have := (mem_allParts.mp hν).2.2
        simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at this
        rw [this]
      · rintro rfl
        refine ⟨?_, rfl⟩
        rw [mem_allParts]
        simp only [List.pairwise_singleton, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq, List.sum_cons, List.sum_nil, Nat.add_zero, true_and, and_true]
        exact hs)
  simpa using h

theorem corner_sharp {c : Nat} (hc : 2 ≤ c) (he : c % 2 = 0) :
    ((cornerList (c - 1) (c / 2)).length : Int) = Plin (c - 1) c + 1 := by
  rw [length_cornerList, cast_sum_map]
  unfold Plin
  have hterm : ∀ ν ∈ allParts (c / 2),
      (fun ν : List Nat => (((c - 1 + 1 - ν.length - 2 * ν.headD 0) / 2 : Nat) : Int)) ν =
        (fun ν : List Nat => (((c - 1 : Nat) : Int) + 1 - (ν.length : Int) -
          2 * (ν.headD 0 : Int)) / 2) ν + (if ν.length == 1 then (1 : Int) else 0) := by
    intro ν hν
    dsimp only
    have h1 := headD_add_length_le hν
    rcases mem_allParts.mp hν with ⟨_, _, hsum⟩
    have hne : ν.length ≠ 0 := by
      intro h0
      rw [List.length_eq_zero_iff] at h0
      subst h0
      simp at hsum
      omega
    split_ifs with h1l
    · rw [beq_iff_eq] at h1l
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h1l
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
      simp only [List.length_cons, List.length_nil, List.headD_cons]
      omega
    · rw [beq_iff_eq] at h1l
      omega
  rw [List.map_congr_left hterm, List.sum_map_add, sum_map_ite_eq_length_filter,
    length_filter_length_one (by omega)]
  simp

end OddPartHooksQuZangConjectureFails.CompB
