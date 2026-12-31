/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.CompBList

/-!
# The position decomposition of the marked cells (Companion B)

Every marked cell of hook length `H` in an odd-part partition of `n` is one element
`(A, t, (U, M, L))` of `Series.markedDecomp H n` (arm `A`, column `j = jOf A t`, the rows `U`
above the marked row, the `H − 1 − A` leg rows `M` and the rows `L` below the leg). We split
`markedDecomp H (H + c)` by the position of the marked cell:

- corner `(1, 1)`: `j = 1`, `U = []`; in bijection with `cornerList H (c / 2)` (pairs
  `(ν, L)`, `ν ⊢ c / 2`, `L` odd in `[2ν₁ + 1, H − ℓ(ν)]`), and empty for odd `c`;
- first column below the corner: `j = 1`, `U ≠ []`; in bijection with the realizable part of
  `colList c` (the triples `(a, U, V)` counted by `Ccol c`);
- first row beyond the corner: `j ≥ 2`, `U = []`; in bijection with the realizable part of
  `rowList (H % 2) c` (the triples `(j, W, e)` counted by `Rrow (H % 2) c`);
- interior: `j ≥ 2`, `U ≠ []`; empty when `c ≤ H + 1` (part (d) of the Outside-Cell Lemma).

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.CompB

open OddPartHooksQuZangConjectureFails
open OddPartHooksQuZangConjectureFails.Core
open OddPartHooksQuZangConjectureFails.Series

/-! ## The elements of `markedDecomp` -/

/-- An element `(A, t, (U, M, L))` of `markedDecomp`. -/
abbrev DT := Nat × Nat × (List Nat × List Nat × List Nat)

/-- The column `j = w − A` of the marked cell. -/
def jOf (A t : Nat) : Nat := if A % 2 = 0 then 1 + 2 * t else 2 + 2 * t

/-- The least odd integer `m ≥ j` (the lower bound for the leg rows). -/
def mOf (A t : Nat) : Nat := (if A % 2 = 0 then 1 else 3) + 2 * t

theorem jOf_spec (A t : Nat) :
    (A % 2 = 0 ∧ jOf A t = 1 + 2 * t ∧ mOf A t = 1 + 2 * t) ∨
    (A % 2 = 1 ∧ jOf A t = 2 + 2 * t ∧ mOf A t = 3 + 2 * t) := by
  unfold jOf mOf
  by_cases h : A % 2 = 0
  · left; simp [h]
  · right; refine ⟨by omega, ?_, ?_⟩ <;> simp [h]

theorem mem_markedDecomp {H n A t : Nat} {U M L : List Nat} :
    (A, t, (U, M, L)) ∈ markedDecomp H n ↔ A < H ∧ t < n + 1 ∧
      U.Pairwise (· ≥ ·) ∧ (∀ a ∈ U, a % 2 = 1 ∧ A + jOf A t ≤ a) ∧
      M.length = H - 1 - A ∧ M.Pairwise (· ≥ ·) ∧
      (∀ a ∈ M, a % 2 = 1 ∧ mOf A t ≤ a ∧ a ≤ A + jOf A t) ∧
      L.Pairwise (· ≥ ·) ∧ (∀ a ∈ L, a % 2 = 1 ∧ a < mOf A t) ∧
      A + jOf A t + U.sum + M.sum + L.sum = n := by
  have hw : mOf A t + 2 * (A / 2) = A + jOf A t := by
    rcases jOf_spec A t with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;> omega
  have hmodd : mOf A t % 2 = 1 := by
    rcases jOf_spec A t with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;> omega
  have key : (A, t, (U, M, L)) ∈ markedDecomp H n ↔ A < H ∧ t < n + 1 ∧
      (U, M, L) ∈ markedAtAM H A (mOf A t) n := by
    unfold markedDecomp mOf
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨A', hA, t', ht, u, hu, rfl, rfl, rfl⟩
      exact ⟨hA, ht, hu⟩
    · rintro ⟨hA, ht, hu⟩
      exact ⟨A, hA, t, ht, (U, M, L), hu, rfl, rfl, rfl⟩
  rw [key, mem_markedAtAM hmodd, hw]

/-- The marked cell is in the first column (`j = 1`). -/
def isJ1 (x : DT) : Bool := x.1 % 2 == 0 && x.2.1 == 0

/-- The marked cell is in the first row (`U = []`). -/
def isTop (x : DT) : Bool := x.2.2.1.isEmpty

theorem mem_filter_filter {α : Type} {l : List α} {p q : α → Bool} {x : α} :
    x ∈ (l.filter p).filter q ↔ x ∈ l ∧ p x = true ∧ q x = true := by
  simp only [List.mem_filter, and_assoc]

theorem jOf_eq_one {A t : Nat} (hA : A % 2 = 0) (ht : t = 0) : jOf A t = 1 := by
  subst ht; unfold jOf; simp [hA]

theorem mOf_eq_one {A t : Nat} (hA : A % 2 = 0) (ht : t = 0) : mOf A t = 1 := by
  subst ht; unfold mOf; simp [hA]

/-- An odd weakly decreasing list is its parts `≥ 3` followed by a run of ones. -/
theorem odd_split {M : List Nat} (hpw : M.Pairwise (· ≥ ·)) (hodd : ∀ x ∈ M, x % 2 = 1) :
    M = M.filter (fun x => decide (3 ≤ x)) ++
      List.replicate (M.length - (M.filter (fun x => decide (3 ≤ x))).length) 1 :=
  eq_filter_append_replicate (by omega) hpw (fun x hx => by have := hodd x hx; omega)

theorem odd_split_sum {M : List Nat} (hpw : M.Pairwise (· ≥ ·)) (hodd : ∀ x ∈ M, x % 2 = 1) :
    M.sum = (M.filter (fun x => decide (3 ≤ x))).sum +
      (M.length - (M.filter (fun x => decide (3 ≤ x))).length) := by
  have h := congrArg List.sum (odd_split hpw hodd)
  rw [List.sum_append, list_sum_replicate_nat] at h
  omega

theorem mem_filter_ge_three {M : List Nat} {x : Nat}
    (hx : x ∈ M.filter (fun x => decide (3 ≤ x))) : x ∈ M ∧ 3 ≤ x := by
  rw [List.mem_filter] at hx
  simpa using hx

/-! ## Corner -/

/-- The odd `L` with `2ν₁ + 1 ≤ L` and `L + ℓ(ν) ≤ H`. -/
def cornerLs (H : Nat) (ν : List Nat) : List Nat :=
  (List.range ((H + 1 - ν.length - 2 * ν.headD 0) / 2)).map (fun i => 2 * ν.headD 0 + 1 + 2 * i)

/-- The corner configurations: pairs `(ν, L)` with `ν ⊢ s` and `L ∈ cornerLs H ν`. -/
def cornerList (H s : Nat) : List (List Nat × Nat) :=
  (allParts s).flatMap (fun ν => (cornerLs H ν).map (fun L => (ν, L)))

theorem mem_cornerLs {H : Nat} {ν : List Nat} {L : Nat} :
    L ∈ cornerLs H ν ↔ L % 2 = 1 ∧ 2 * ν.headD 0 + 1 ≤ L ∧ L + ν.length ≤ H := by
  simp only [cornerLs, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨(L - 2 * ν.headD 0 - 1) / 2, by omega, by omega⟩

theorem nodup_cornerLs (H : Nat) (ν : List Nat) : (cornerLs H ν).Nodup :=
  List.nodup_range.map (fun _ _ h => by omega)

theorem mem_cornerList {H s : Nat} {ν : List Nat} {L : Nat} :
    (ν, L) ∈ cornerList H s ↔
      ν ∈ allParts s ∧ L % 2 = 1 ∧ 2 * ν.headD 0 + 1 ≤ L ∧ L + ν.length ≤ H := by
  simp only [cornerList, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨ν', hν', L', hL', rfl, rfl⟩
    exact ⟨hν', mem_cornerLs.mp hL'⟩
  · rintro ⟨hν, hL⟩
    exact ⟨ν, hν, L, mem_cornerLs.mpr hL, rfl, rfl⟩

theorem nodup_cornerList (H s : Nat) : (cornerList H s).Nodup :=
  nodup_flatMap_of_tag Prod.fst (nodup_allParts s)
    (fun ν _ => (nodup_cornerLs H ν).map (fun _ _ h => (Prod.mk.inj h).2))
    (fun ν _ x hx => by obtain ⟨L, _, rfl⟩ := List.mem_map.mp hx; rfl)

theorem length_cornerList (H s : Nat) :
    (cornerList H s).length =
      ((allParts s).map (fun ν => (H + 1 - ν.length - 2 * ν.headD 0) / 2)).sum := by
  simp [cornerList, cornerLs, List.length_flatMap]

/-- `(ν, L) ↦ (L − 1, 0, ([], (2ν + 1) ++ 1^{H − L − ℓ(ν)}, []))`. -/
def cornerTo (H : Nat) (y : List Nat × Nat) : DT :=
  (y.2 - 1, 0, ([], y.1.map (fun x => 2 * x + 1) ++ List.replicate (H - y.2 - y.1.length) 1, []))

def cornerFrom (x : DT) : List Nat × Nat :=
  ((x.2.2.2.1.filter (fun a => decide (3 ≤ a))).map (· / 2), x.1 + 1)

theorem corner_from_mem {H c : Nat} {x : DT}
    (hx : x ∈ ((markedDecomp H (H + c)).filter isJ1).filter isTop) :
    c % 2 = 0 ∧ cornerFrom x ∈ cornerList H (c / 2) ∧ cornerTo H (cornerFrom x) = x := by
  obtain ⟨A, t, U, M, L⟩ := x
  rw [mem_filter_filter] at hx
  obtain ⟨hmem, hj, htop⟩ := hx
  simp only [isJ1, isTop, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hj htop
  obtain ⟨hAe, rfl⟩ := hj
  subst htop
  rw [mem_markedDecomp, jOf_eq_one hAe rfl, mOf_eq_one hAe rfl] at hmem
  obtain ⟨hA, -, -, -, hMlen, hMpw, hMall, -, hLall, hsum⟩ := hmem
  have hL : L = [] :=
    List.eq_nil_iff_forall_not_mem.mpr (fun a ha => by have := hLall a ha; omega)
  subst hL
  have hModd : ∀ x ∈ M, x % 2 = 1 := fun x hx => (hMall x hx).1
  have hMsum := odd_split_sum hMpw hModd
  have hsplit := odd_split hMpw hModd
  set F := M.filter (fun x => decide (3 ≤ x)) with hF
  have hFmem : ∀ x ∈ F, x % 2 = 1 ∧ 3 ≤ x ∧ x ≤ A + 1 := by
    intro x hx
    obtain ⟨hxM, hx3⟩ := mem_filter_ge_three hx
    exact ⟨(hMall x hxM).1, hx3, (hMall x hxM).2.2⟩
  have hFlen : F.length ≤ M.length := List.length_filter_le _ _
  have hFpw : F.Pairwise (· ≥ ·) := hMpw.filter _
  set ν := F.map (· / 2) with hν
  have hνF : ν.map (fun x => 2 * x + 1) = F := by
    rw [hν, List.map_map]
    conv_rhs => rw [← List.map_id F]
    apply List.map_congr_left
    intro x hx
    have := (hFmem x hx).1
    simp only [Function.comp_apply, id]
    omega
  have hνlen : ν.length = F.length := by rw [hν, List.length_map]
  have hνsum : F.sum = 2 * ν.sum + ν.length := by
    rw [← sum_map_two_mul_add_one, hνF]
  simp only [List.sum_nil, Nat.add_zero] at hsum
  have hc : c = 2 * ν.sum := by omega
  refine ⟨by omega, ?_, ?_⟩
  · show (ν, A + 1) ∈ cornerList H (c / 2)
    rw [mem_cornerList]
    refine ⟨?_, by omega, ?_, by omega⟩
    · rw [mem_allParts]
      refine ⟨?_, ?_, by omega⟩
      · exact pairwise_map_mono hFpw _ (fun x y h => Nat.div_le_div_right h)
      · intro a ha
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
        have := (hFmem y hy).2.1
        omega
    · rcases headD_eq_zero_or_mem ν with h0 | hm
      · omega
      · obtain ⟨y, hy, hyeq⟩ := List.mem_map.mp hm
        have := hFmem y hy
        omega
  · show (A + 1 - 1, 0, ([], ν.map (fun x => 2 * x + 1) ++
      List.replicate (H - (A + 1) - ν.length) 1, [])) = (A, 0, ([], M, []))
    rw [hνF]
    have hk : H - (A + 1) - ν.length = M.length - F.length := by omega
    rw [hk, ← hsplit]
    simp

theorem corner_to_mem {H s : Nat} {y : List Nat × Nat} (hy : y ∈ cornerList H s) :
    cornerTo H y ∈ ((markedDecomp H (H + 2 * s)).filter isJ1).filter isTop ∧
      cornerFrom (cornerTo H y) = y := by
  obtain ⟨ν, L⟩ := y
  rw [mem_cornerList] at hy
  obtain ⟨hν, hLodd, hL1, hL2⟩ := hy
  rcases mem_allParts.mp hν with ⟨hνpw, hνpos, hνsum⟩
  have hAe : (L - 1) % 2 = 0 := by omega
  have hX3 : ∀ x ∈ ν.map (fun x => 2 * x + 1), 3 ≤ x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hνpos y hy
    omega
  have hfilt : (ν.map (fun x => 2 * x + 1) ++ List.replicate (H - L - ν.length) 1).filter
      (fun a => decide (3 ≤ a)) = ν.map (fun x => 2 * x + 1) :=
    filter_append_replicate (by omega) hX3 _
  refine ⟨?_, ?_⟩
  · rw [mem_filter_filter]
    refine ⟨?_, ?_, ?_⟩
    · show (L - 1, 0, ([], ν.map (fun x => 2 * x + 1) ++ List.replicate (H - L - ν.length) 1,
        [])) ∈ markedDecomp H (H + 2 * s)
      rw [mem_markedDecomp, jOf_eq_one hAe rfl, mOf_eq_one hAe rfl]
      refine ⟨by omega, by omega, List.Pairwise.nil, by simp, ?_, ?_, ?_, List.Pairwise.nil,
        by simp, ?_⟩
      · simp only [List.length_append, List.length_map, List.length_replicate]
        omega
      · exact pairwise_append_replicate (pairwise_map_mono hνpw _ (fun x y h => by omega))
          (fun x hx => by have := hX3 x hx; omega) _
      · intro a ha
        rcases List.mem_append.mp ha with h | h
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
          have := le_headD_of_mem hνpw hy
          omega
        · rw [List.eq_of_mem_replicate h]
          omega
      · simp only [List.sum_append, List.sum_nil, sum_map_two_mul_add_one,
          list_sum_replicate_nat]
        omega
    · simp [cornerTo, isJ1, hAe]
    · simp [cornerTo, isTop]
  · show ((((ν.map (fun x => 2 * x + 1) ++ List.replicate (H - L - ν.length) 1).filter
      (fun a => decide (3 ≤ a))).map (· / 2)), L - 1 + 1) = (ν, L)
    rw [hfilt, List.map_map]
    simp only [Prod.mk.injEq]
    refine ⟨?_, by omega⟩
    conv_rhs => rw [← List.map_id ν]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply, id]
    omega

theorem corner_count (H c : Nat) :
    (((markedDecomp H (H + c)).filter isJ1).filter isTop).length =
      if c % 2 = 0 then (cornerList H (c / 2)).length else 0 := by
  split_ifs with hc
  · have hcs : H + c = H + 2 * (c / 2) := by omega
    apply length_eq_of_bij cornerFrom (cornerTo H)
      (((nodup_markedDecomp H _).filter _).filter _) (nodup_cornerList H (c / 2))
    · intro x hx; exact (corner_from_mem hx).2.1
    · intro y hy; rw [hcs]; exact (corner_to_mem hy).1
    · intro x hx; exact (corner_from_mem hx).2.2
    · intro y hy; exact (corner_to_mem hy).2
  · rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
    intro x hx
    exact hc (corner_from_mem hx).1

/-! ## First column -/

/-- The first-column configurations `(a, U, V)` counted by `Ccol c`. -/
def colList (c : Nat) : List (Nat × List Nat × List Nat) :=
  ((List.range c).filter (fun a => a % 2 == 0)).flatMap (fun a =>
    (List.range' (a + 1) (c - a)).flatMap (fun u =>
      ((allParts u).filter (fun U => U.all (fun x => x % 2 == 1 && decide (a + 1 ≤ x)))).flatMap
        (fun U =>
          ((allParts (c - u)).filter (fun V => V.all (fun x => x % 2 == 0 && decide (x ≤ a)))).map
            (fun V => (a, U, V)))))

theorem length_colList (c : Nat) : (colList c).length = Ccol c := by
  unfold colList Ccol
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro u _
  rw [List.length_flatMap]
  simp only [List.length_map, list_sum_map_const]

theorem mem_colList {c a : Nat} {U V : List Nat} :
    (a, U, V) ∈ colList c ↔ a % 2 = 0 ∧ a < c ∧ a + 1 ≤ U.sum ∧ U.sum ≤ c ∧
      U.Pairwise (· ≥ ·) ∧ (∀ x ∈ U, 1 ≤ x ∧ x % 2 = 1 ∧ a + 1 ≤ x) ∧
      V.Pairwise (· ≥ ·) ∧ (∀ x ∈ V, 1 ≤ x ∧ x % 2 = 0 ∧ x ≤ a) ∧ U.sum + V.sum = c := by
  simp only [colList, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_range'_1,
    List.mem_map, Prod.mk.injEq, mem_allParts, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a', ⟨ha, hae⟩, u, ⟨hu1, hu2⟩, U', ⟨⟨hUpw, hUpos, hUsum⟩, hUall⟩, V',
      ⟨⟨hVpw, hVpos, hVsum⟩, hVall⟩, rfl, rfl, rfl⟩
    exact ⟨hae, ha, by omega, by omega, hUpw, fun x hx => ⟨hUpos x hx, hUall x hx⟩, hVpw,
      fun x hx => ⟨hVpos x hx, hVall x hx⟩, by omega⟩
  · rintro ⟨hae, ha, hu1, hu2, hUpw, hUall, hVpw, hVall, hsum⟩
    exact ⟨a, ⟨ha, hae⟩, U.sum, ⟨hu1, by omega⟩, U,
      ⟨⟨hUpw, fun x hx => (hUall x hx).1, rfl⟩, fun x hx => (hUall x hx).2⟩, V,
      ⟨⟨hVpw, fun x hx => (hVall x hx).1, by omega⟩, fun x hx => (hVall x hx).2⟩, rfl, rfl, rfl⟩

theorem nodup_colList (c : Nat) : (colList c).Nodup := by
  unfold colList
  refine nodup_flatMap_of_tag (fun y => y.1) (List.nodup_range.filter _) ?_ ?_
  · intro a _
    refine nodup_flatMap_of_tag (fun y => y.2.1.sum) List.nodup_range' ?_ ?_
    · intro u _
      refine nodup_flatMap_of_tag (fun y => y.2.1) ((nodup_allParts u).filter _) ?_ ?_
      · intro U _
        exact ((nodup_allParts _).filter _).map
          (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)
      · intro U _ y hy
        obtain ⟨V, _, rfl⟩ := List.mem_map.mp hy
        rfl
    · intro u _ y hy
      obtain ⟨U, hU, hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨V, _, rfl⟩ := List.mem_map.mp hy
      exact (mem_allParts.mp (List.mem_filter.mp hU).1).2.2
  · intro a _ y hy
    obtain ⟨u, _, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨U, _, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨V, _, rfl⟩ := List.mem_map.mp hy
    rfl

/-- The first-column configuration `(a, U, V)` is realizable at hook length `H`. -/
def colOK (H : Nat) (y : Nat × List Nat × List Nat) : Bool := decide (y.1 + 1 + y.2.2.length ≤ H)

/-- `(a, U, V) ↦ (a, 0, (U, (V + 1) ++ 1^{H − 1 − a − ℓ(V)}, []))`. -/
def colTo (H : Nat) (y : Nat × List Nat × List Nat) : DT :=
  (y.1, 0, (y.2.1, y.2.2.map (· + 1) ++ List.replicate (H - 1 - y.1 - y.2.2.length) 1, []))

def colFrom (x : DT) : Nat × List Nat × List Nat :=
  (x.1, x.2.2.1, (x.2.2.2.1.filter (fun a => decide (3 ≤ a))).map (· - 1))

theorem col_from_mem {H c : Nat} {x : DT}
    (hx : x ∈ ((markedDecomp H (H + c)).filter isJ1).filter (fun x => !isTop x)) :
    colFrom x ∈ (colList c).filter (colOK H) ∧ colTo H (colFrom x) = x := by
  obtain ⟨A, t, U, M, L⟩ := x
  rw [mem_filter_filter] at hx
  obtain ⟨hmem, hj, htop⟩ := hx
  simp only [isJ1, isTop, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hj htop
  obtain ⟨hAe, rfl⟩ := hj
  rw [mem_markedDecomp, jOf_eq_one hAe rfl, mOf_eq_one hAe rfl] at hmem
  obtain ⟨hA, -, hUpw, hUall, hMlen, hMpw, hMall, -, hLall, hsum⟩ := hmem
  have hL : L = [] :=
    List.eq_nil_iff_forall_not_mem.mpr (fun a ha => by have := hLall a ha; omega)
  subst hL
  have hModd : ∀ x ∈ M, x % 2 = 1 := fun x hx => (hMall x hx).1
  have hMsum := odd_split_sum hMpw hModd
  have hsplit := odd_split hMpw hModd
  set F := M.filter (fun x => decide (3 ≤ x)) with hF
  have hFmem : ∀ x ∈ F, x % 2 = 1 ∧ 3 ≤ x ∧ x ≤ A + 1 := by
    intro x hx
    obtain ⟨hxM, hx3⟩ := mem_filter_ge_three hx
    exact ⟨(hMall x hxM).1, hx3, (hMall x hxM).2.2⟩
  have hFlen : F.length ≤ M.length := List.length_filter_le _ _
  have hFpw : F.Pairwise (· ≥ ·) := hMpw.filter _
  set V := F.map (· - 1) with hV
  have hVF : V.map (· + 1) = F := by
    rw [hV, List.map_map]
    conv_rhs => rw [← List.map_id F]
    apply List.map_congr_left
    intro x hx
    have := (hFmem x hx).2.1
    simp only [Function.comp_apply, id]
    omega
  have hVlen : V.length = F.length := by rw [hV, List.length_map]
  have hVsum : V.sum + 1 * F.length = F.sum :=
    sum_map_sub_const (fun x hx => by have := (hFmem x hx).2.1; omega)
  have hUsum : A + 1 ≤ U.sum := by
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil U htop
    have := (hUall u hu).2
    have := sum_ge_mem hu
    omega
  simp only [List.sum_nil, Nat.add_zero] at hsum
  refine ⟨?_, ?_⟩
  · show (A, U, V) ∈ (colList c).filter (colOK H)
    rw [List.mem_filter, mem_colList]
    refine ⟨⟨hAe, by omega, hUsum, by omega, hUpw,
      fun x hx => ⟨by have := (hUall x hx).1; omega, (hUall x hx).1, (hUall x hx).2⟩,
      pairwise_map_mono hFpw _ (fun x y h => by omega), ?_, by omega⟩, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have := hFmem y hy
      omega
    · simp only [colOK, decide_eq_true_eq]
      omega
  · show (A, 0, (U, V.map (· + 1) ++ List.replicate (H - 1 - A - V.length) 1, [])) =
      (A, 0, (U, M, []))
    rw [hVF]
    have hk : H - 1 - A - V.length = M.length - F.length := by omega
    rw [hk, ← hsplit]

theorem col_to_mem {H c : Nat} {y : Nat × List Nat × List Nat}
    (hy : y ∈ (colList c).filter (colOK H)) :
    colTo H y ∈ ((markedDecomp H (H + c)).filter isJ1).filter (fun x => !isTop x) ∧
      colFrom (colTo H y) = y := by
  obtain ⟨a, U, V⟩ := y
  rw [List.mem_filter, mem_colList] at hy
  obtain ⟨⟨hae, hac, hu1, hu2, hUpw, hUall, hVpw, hVall, hsum⟩, hok⟩ := hy
  simp only [colOK, decide_eq_true_eq] at hok
  have hX3 : ∀ x ∈ V.map (· + 1), 3 ≤ x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hVall y hy
    omega
  have hfilt : (V.map (· + 1) ++ List.replicate (H - 1 - a - V.length) 1).filter
      (fun a => decide (3 ≤ a)) = V.map (· + 1) :=
    filter_append_replicate (by omega) hX3 _
  have hUne : U ≠ [] := by
    rintro rfl
    simp at hu1
  refine ⟨?_, ?_⟩
  · rw [mem_filter_filter]
    refine ⟨?_, ?_, ?_⟩
    · show (a, 0, (U, V.map (· + 1) ++ List.replicate (H - 1 - a - V.length) 1, [])) ∈
        markedDecomp H (H + c)
      rw [mem_markedDecomp, jOf_eq_one hae rfl, mOf_eq_one hae rfl]
      refine ⟨by omega, by omega, hUpw, fun x hx => ⟨(hUall x hx).2.1, (hUall x hx).2.2⟩, ?_, ?_,
        ?_, List.Pairwise.nil, by simp, ?_⟩
      · simp only [List.length_append, List.length_map, List.length_replicate]
        omega
      · exact pairwise_append_replicate (pairwise_map_mono hVpw _ (fun x y h => by omega))
          (fun x hx => by have := hX3 x hx; omega) _
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
          have := hVall y hy
          omega
        · rw [List.eq_of_mem_replicate h]
          omega
      · have := sum_map_add_const V 1
        simp only [List.sum_append, List.sum_nil, list_sum_replicate_nat]
        omega
    · simp [colTo, isJ1, hae]
    · simpa [colTo, isTop] using hUne
  · show (a, U, ((V.map (· + 1) ++ List.replicate (H - 1 - a - V.length) 1).filter
      (fun a => decide (3 ≤ a))).map (· - 1)) = (a, U, V)
    rw [hfilt, List.map_map]
    simp only [Prod.mk.injEq, true_and]
    conv_rhs => rw [← List.map_id V]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply, id]
    omega

theorem col_count (H c : Nat) :
    (((markedDecomp H (H + c)).filter isJ1).filter (fun x => !isTop x)).length =
      ((colList c).filter (colOK H)).length := by
  apply length_eq_of_bij colFrom (colTo H)
    (((nodup_markedDecomp H _).filter _).filter _) ((nodup_colList c).filter _)
  · intro x hx; exact (col_from_mem hx).1
  · intro y hy; exact (col_to_mem hy).1
  · intro x hx; exact (col_from_mem hx).2
  · intro y hy; exact (col_to_mem hy).2

/-! ## First row -/

/-- The first-row configurations `(j, W, e)` counted by `Rrow ε c`. -/
def rowList (ε c : Nat) : List (Nat × List Nat × List Nat) :=
  (List.range' 2 c).flatMap (fun j =>
    (List.range (c + 2 - j)).flatMap (fun m =>
      ((allParts m).filter (fun w => w.all (fun x => x % 2 == 1 && decide (x < j)))).flatMap
        (fun W =>
          ((allParts (c + 1 - j - m)).filter (fun e =>
            e.all (fun x => x % 2 == 0 && decide (j ≤ x + 1)) &&
              (e.length + ε + j) % 2 == 0)).map (fun e => (j, W, e)))))

theorem length_rowList (ε c : Nat) : (rowList ε c).length = Rrow ε c := by
  unfold rowList Rrow
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro j _
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro m _
  rw [List.length_flatMap]
  simp only [List.length_map, list_sum_map_const]

theorem mem_rowList {ε c j : Nat} {W e : List Nat} :
    (j, W, e) ∈ rowList ε c ↔ 2 ≤ j ∧ j ≤ c + 1 ∧ W.sum + j ≤ c + 1 ∧
      W.Pairwise (· ≥ ·) ∧ (∀ x ∈ W, 1 ≤ x ∧ x % 2 = 1 ∧ x < j) ∧
      e.Pairwise (· ≥ ·) ∧ (∀ x ∈ e, 1 ≤ x ∧ x % 2 = 0 ∧ j ≤ x + 1) ∧
      (e.length + ε + j) % 2 = 0 ∧ e.sum + W.sum + j = c + 1 := by
  simp only [rowList, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_range'_1,
    List.mem_map, Prod.mk.injEq, mem_allParts, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j', ⟨hj1, hj2⟩, m, hm, W', ⟨⟨hWpw, hWpos, hWsum⟩, hWall⟩, e',
      ⟨⟨hepw, hepos, hesum⟩, heall, hpar⟩, rfl, rfl, rfl⟩
    exact ⟨hj1, by omega, by omega, hWpw, fun x hx => ⟨hWpos x hx, hWall x hx⟩, hepw,
      fun x hx => ⟨hepos x hx, heall x hx⟩, hpar, by omega⟩
  · rintro ⟨hj1, hj2, hW, hWpw, hWall, hepw, heall, hpar, hsum⟩
    exact ⟨j, ⟨hj1, by omega⟩, W.sum, by omega, W,
      ⟨⟨hWpw, fun x hx => (hWall x hx).1, rfl⟩, fun x hx => (hWall x hx).2⟩, e,
      ⟨⟨hepw, fun x hx => (heall x hx).1, by omega⟩, fun x hx => (heall x hx).2, hpar⟩,
      rfl, rfl, rfl⟩

theorem nodup_rowList (ε c : Nat) : (rowList ε c).Nodup := by
  unfold rowList
  refine nodup_flatMap_of_tag (fun y => y.1) List.nodup_range' ?_ ?_
  · intro j _
    refine nodup_flatMap_of_tag (fun y => y.2.1.sum) List.nodup_range ?_ ?_
    · intro m _
      refine nodup_flatMap_of_tag (fun y => y.2.1) ((nodup_allParts m).filter _) ?_ ?_
      · intro W _
        exact ((nodup_allParts _).filter _).map
          (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)
      · intro W _ y hy
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hy
        rfl
    · intro m _ y hy
      obtain ⟨W, hW, hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hy
      exact (mem_allParts.mp (List.mem_filter.mp hW).1).2.2
  · intro j _ y hy
    obtain ⟨m, _, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨W, _, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hy
    rfl

/-- The first-row configuration `(j, W, e)` is realizable at hook length `H`: the arm
`A = H − 1 − ℓ(e)` is defined and the marked width `w = A + j` bounds the leg rows. -/
def rowOK (H : Nat) (y : Nat × List Nat × List Nat) : Bool :=
  decide (y.2.2.length + 1 ≤ H ∧ y.2.2.headD 0 + y.2.2.length + 2 ≤ H + y.1)

/-- `(j, W, e) ↦ (H − 1 − ℓ(e), ⌊(j − 1)/2⌋, ([], e + 1, W))`. -/
def rowTo (H : Nat) (y : Nat × List Nat × List Nat) : DT :=
  (H - 1 - y.2.2.length, (y.1 - 1) / 2, ([], y.2.2.map (· + 1), y.2.1))

def rowFrom (x : DT) : Nat × List Nat × List Nat :=
  (jOf x.1 x.2.1, x.2.2.2.2, x.2.2.2.1.map (· - 1))

theorem row_from_mem {H c : Nat} {x : DT}
    (hx : x ∈ ((markedDecomp H (H + c)).filter (fun x => !isJ1 x)).filter isTop) :
    rowFrom x ∈ (rowList (H % 2) c).filter (rowOK H) ∧ rowTo H (rowFrom x) = x := by
  obtain ⟨A, t, U, M, L⟩ := x
  rw [mem_filter_filter] at hx
  obtain ⟨hmem, hj, htop⟩ := hx
  simp only [isJ1, isTop, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    List.isEmpty_iff] at hj htop
  subst htop
  rw [mem_markedDecomp] at hmem
  obtain ⟨hA, -, -, -, hMlen, hMpw, hMall, hLpw, hLall, hsum⟩ := hmem
  have hspec := jOf_spec A t
  have hj2 : 2 ≤ jOf A t := by
    rcases hspec with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;> rcases hj with hj | hj <;> omega
  have hjm : jOf A t ≤ mOf A t := by
    rcases hspec with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;> omega
  have hw : (A + jOf A t) % 2 = 1 := by
    rcases hspec with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;> omega
  have hMsum : (M.map (· - 1)).sum + 1 * M.length = M.sum :=
    sum_map_sub_const (fun x hx => by have := (hMall x hx).2.1; omega)
  have hMe : (M.map (· - 1)).map (· + 1) = M := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id M]
    apply List.map_congr_left
    intro x hx
    have := (hMall x hx).2.1
    simp only [Function.comp_apply, id]
    omega
  simp only [List.sum_nil, Nat.add_zero] at hsum
  refine ⟨?_, ?_⟩
  · show (jOf A t, L, M.map (· - 1)) ∈ (rowList (H % 2) c).filter (rowOK H)
    rw [List.mem_filter, mem_rowList]
    refine ⟨⟨hj2, by omega, by omega, hLpw, ?_, pairwise_map_mono hMpw _ (fun x y h => by omega),
      ?_, ?_, by omega⟩, ?_⟩
    · intro x hx
      have := hLall x hx
      refine ⟨by omega, this.1, ?_⟩
      rcases hspec with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;> omega
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have := hMall y hy
      omega
    · simp only [List.length_map]
      omega
    · simp only [rowOK, decide_eq_true_eq, List.length_map]
      refine ⟨by omega, ?_⟩
      rcases headD_eq_zero_or_mem (M.map (· - 1)) with h0 | hm
      · omega
      · obtain ⟨y, hy, hyeq⟩ := List.mem_map.mp hm
        have := hMall y hy
        omega
  · show (H - 1 - (M.map (· - 1)).length, (jOf A t - 1) / 2, ([], (M.map (· - 1)).map (· + 1),
      L)) = (A, t, ([], M, L))
    rw [hMe, List.length_map]
    simp only [Prod.mk.injEq, and_true]
    refine ⟨by omega, ?_⟩
    rcases hspec with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;> omega

theorem row_to_mem {H c : Nat} {y : Nat × List Nat × List Nat}
    (hy : y ∈ (rowList (H % 2) c).filter (rowOK H)) :
    rowTo H y ∈ ((markedDecomp H (H + c)).filter (fun x => !isJ1 x)).filter isTop ∧
      rowFrom (rowTo H y) = y := by
  obtain ⟨j, W, e⟩ := y
  rw [List.mem_filter, mem_rowList] at hy
  obtain ⟨⟨hj1, hj2, hW, hWpw, hWall, hepw, heall, hpar, hsum⟩, hok⟩ := hy
  simp only [rowOK, decide_eq_true_eq] at hok
  have hspec := jOf_spec (H - 1 - e.length) ((j - 1) / 2)
  have hjj : jOf (H - 1 - e.length) ((j - 1) / 2) = j := by
    rcases hspec with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;> omega
  have hesum := sum_map_add_const e 1
  have hee : (e.map (· + 1)).map (· - 1) = e := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id e]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply, id]
    omega
  refine ⟨?_, ?_⟩
  · rw [mem_filter_filter]
    refine ⟨?_, ?_, ?_⟩
    · show (H - 1 - e.length, (j - 1) / 2, ([], e.map (· + 1), W)) ∈ markedDecomp H (H + c)
      rw [mem_markedDecomp, hjj]
      refine ⟨by omega, by omega, List.Pairwise.nil, by simp, by simp only [List.length_map]; omega,
        pairwise_map_mono hepw _ (fun x y h => by omega), ?_, hWpw, ?_, ?_⟩
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have := heall y hy
        have := le_headD_of_mem hepw hy
        rcases hspec with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;> omega
      · intro x hx
        have := hWall x hx
        rcases hspec with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;> omega
      · simp only [List.sum_nil, Nat.add_zero]
        omega
    · simp only [rowTo, isJ1, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      rcases hspec with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
      · right; omega
      · left; omega
    · simp [rowTo, isTop]
  · show (jOf (H - 1 - e.length) ((j - 1) / 2), W, (e.map (· + 1)).map (· - 1)) = (j, W, e)
    rw [hjj, hee]

theorem row_count (H c : Nat) :
    (((markedDecomp H (H + c)).filter (fun x => !isJ1 x)).filter isTop).length =
      ((rowList (H % 2) c).filter (rowOK H)).length := by
  apply length_eq_of_bij rowFrom (rowTo H)
    (((nodup_markedDecomp H _).filter _).filter _) ((nodup_rowList _ c).filter _)
  · intro x hx; exact (row_from_mem hx).1
  · intro y hy; exact (row_to_mem hy).1
  · intro x hx; exact (row_from_mem hx).2
  · intro y hy; exact (row_to_mem hy).2

/-! ## Interior -/

theorem interior_count {H c : Nat} (hc : c ≤ H + 1) :
    (((markedDecomp H (H + c)).filter (fun x => !isJ1 x)).filter (fun x => !isTop x)).length =
      0 := by
  rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
  intro x hx
  obtain ⟨A, t, U, M, L⟩ := x
  rw [mem_filter_filter] at hx
  obtain ⟨hmem, hj, htop⟩ := hx
  simp only [isJ1, isTop, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    List.isEmpty_eq_false_iff] at hj htop
  rw [mem_markedDecomp] at hmem
  obtain ⟨hA, -, -, hUall, hMlen, -, hMall, -, -, hsum⟩ := hmem
  have hspec := jOf_spec A t
  have hm3 : 3 ≤ mOf A t := by
    rcases hspec with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;> rcases hj with hj | hj <;> omega
  have hj2 : 2 ≤ jOf A t := by
    rcases hspec with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ <;> rcases hj with hj | hj <;> omega
  have hU : A + jOf A t ≤ U.sum := by
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil U htop
    have := (hUall u hu).2
    have := sum_ge_mem hu
    omega
  have hM : 3 * M.length ≤ M.sum :=
    mul_length_le_sum (fun x hx => by have := (hMall x hx).2.1; omega)
  omega

/-! ## The decomposition -/

/-- **Position decomposition.** For `H ≥ 1` and `c ≤ H + 1`, the marked cells split into the
corner, first-column and first-row configurations. -/
theorem b_decomp {H c : Nat} (hH : 1 ≤ H) (hc : c ≤ H + 1) :
    b H (H + c) = (if c % 2 = 0 then (cornerList H (c / 2)).length else 0) +
      ((colList c).filter (colOK H)).length + ((rowList (H % 2) c).filter (rowOK H)).length := by
  rw [b_eq_markedDecomp_length hH, List.length_eq_length_filter_add isJ1,
    List.length_eq_length_filter_add isTop (l := (markedDecomp H (H + c)).filter isJ1),
    List.length_eq_length_filter_add isTop
      (l := (markedDecomp H (H + c)).filter (fun x => !isJ1 x)),
    corner_count, col_count, row_count, interior_count hc]
  omega

end OddPartHooksQuZangConjectureFails.CompB
