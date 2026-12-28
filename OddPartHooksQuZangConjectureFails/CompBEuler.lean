/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.CompBDecomp

/-!
# The first-column count is OEIS A090868 (Companion B)

A bijective proof of `Ccol c = Ccount c`, the Euler-identity step
`Σ_{a even} (O_{>a}(x) − 1) E_{≤a}(x) = (x²; x²)_∞^{−1} Σ_{m ≥ 1} x^m / (1 − x^{2m})`.

A first-column configuration `(a, U, V)` (`U` nonempty, odd parts `≥ a + 1`; `V` even parts
`≤ a`) goes to the partition with `m = ℓ(U)` copies of the odd part `o = a + 1 − V₁` and the even
parts `(U_i − o)_{>0} ++ V`. Conversely, a partition of `c` whose odd parts all equal `o`
(multiplicity `m ≥ 1`) with even parts `E` goes to `a = o − 1 + E_{m+1}`,
`U_i = E_i + o` (`i ≤ m`, `E` padded by zeros) and `V = (E_{m+1}, E_{m+2}, …)`.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.CompB

open OddPartHooksQuZangConjectureFails
open OddPartHooksQuZangConjectureFails.Core
open OddPartHooksQuZangConjectureFails.Series

/-! ## Helpers -/

theorem oneOddSize_eq_true {ν : List Nat} :
    oneOddSize ν = true ↔
      ∃ o m, 1 ≤ m ∧ ν.filter (fun a => a % 2 == 1) = List.replicate m o := by
  cases h : ν.filter (fun a => a % 2 == 1) with
  | nil =>
    simp only [oneOddSize, h, Bool.false_eq_true, false_iff]
    rintro ⟨o, m, hm, hrep⟩
    cases m with
    | zero => omega
    | succ m => simp [List.replicate_succ] at hrep
  | cons a t =>
    simp only [oneOddSize, h, List.all_eq_true, beq_iff_eq]
    constructor
    · intro hall
      refine ⟨a, t.length + 1, by omega, ?_⟩
      rw [List.replicate_succ]
      congr 1
      exact List.eq_replicate_iff.mpr ⟨rfl, hall⟩
    · rintro ⟨o, m, hm, hrep⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [List.replicate_succ] at hrep
      obtain ⟨rfl, rfl⟩ := List.cons.inj hrep
      intro x hx
      exact List.eq_of_mem_replicate hx

theorem sum_filter_pos (X : List Nat) : (X.filter (fun x => decide (1 ≤ x))).sum = X.sum := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    rw [List.filter_cons]
    by_cases h : 1 ≤ a
    · simp [h, ih]
    · have : a = 0 := by omega
      subst this
      simp [ih]

theorem headD_replicate {m o : Nat} (hm : 1 ≤ m) : (List.replicate m o).headD 0 = o := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rfl

theorem sum_take_add_sum_drop (E : List Nat) (m : Nat) :
    (E.take m).sum + (E.drop m).sum = E.sum := by
  have h := congrArg List.sum (List.take_append_drop m E)
  rw [List.sum_append] at h
  exact h

/-- Dropping the zeros of a weakly decreasing `X` and appending `V`: the first `m = ℓ(X)` entries,
padded by zeros, give back `X`, and the rest is `V` (all entries of `X` are positive when
`V ≠ []`). -/
theorem pad_drop {X V : List Nat} {m : Nat} (hlen : X.length = m) (hpw : X.Pairwise (· ≥ ·))
    (hpos : V ≠ [] → ∀ x ∈ X, 1 ≤ x) :
    (X.filter (fun x => decide (1 ≤ x)) ++ V).drop m = V ∧
      (X.filter (fun x => decide (1 ≤ x)) ++ V).take m ++
        List.replicate (m - (X.filter (fun x => decide (1 ≤ x)) ++ V).length) 0 = X := by
  have hfl : (X.filter (fun x => decide (1 ≤ x))).length ≤ m :=
    hlen ▸ List.length_filter_le _ _
  by_cases hV : V = []
  · subst hV
    simp only [List.append_nil]
    refine ⟨List.drop_eq_nil_of_le hfl, ?_⟩
    rw [List.take_of_length_le hfl]
    have h := eq_filter_append_replicate (b := 0) (t := 1) (by omega) hpw
      (fun x _ => by omega)
    rw [hlen] at h
    exact h.symm
  · have hX : X.filter (fun x => decide (1 ≤ x)) = X :=
      List.filter_eq_self.mpr (fun x hx => by simpa using hpos hV x hx)
    rw [hX]
    refine ⟨List.drop_left' hlen, ?_⟩
    rw [List.take_left' hlen, List.length_append, hlen,
      show m - (m + V.length) = 0 by omega, List.replicate_zero, List.append_nil]

theorem length_pad (E : List Nat) (m : Nat) :
    (E.take m ++ List.replicate (m - E.length) 0).length = m := by
  simp only [List.length_append, List.length_take, List.length_replicate]
  omega

theorem mem_pad {E : List Nat} {m p : Nat} (hp : p ∈ E.take m ++ List.replicate (m - E.length) 0) :
    p ∈ E ∨ (p = 0 ∧ E.drop m = []) := by
  rcases List.mem_append.mp hp with h | h
  · exact Or.inl (List.mem_of_mem_take h)
  · rw [List.mem_replicate] at h
    exact Or.inr ⟨h.2, List.drop_eq_nil_of_le (by omega)⟩

theorem pad_ge_headD_drop {E : List Nat} (hpw : E.Pairwise (· ≥ ·)) {m p : Nat}
    (hp : p ∈ E.take m ++ List.replicate (m - E.length) 0) : (E.drop m).headD 0 ≤ p := by
  rcases List.mem_append.mp hp with h | h
  · rcases headD_eq_zero_or_mem (E.drop m) with h0 | hd
    · omega
    · have hpw' : (E.take m ++ E.drop m).Pairwise (· ≥ ·) := by
        rw [List.take_append_drop]; exact hpw
      exact (List.pairwise_append.mp hpw').2.2 p h _ hd
  · rw [List.mem_replicate] at h
    rw [List.drop_eq_nil_of_le (by omega)]
    simp

theorem pairwise_pad {E : List Nat} (hpw : E.Pairwise (· ≥ ·)) (m : Nat) :
    (E.take m ++ List.replicate (m - E.length) 0).Pairwise (· ≥ ·) :=
  pairwise_append_replicate (hpw.sublist (List.take_sublist _ _)) (fun _ _ => Nat.zero_le _) _

theorem sum_pad (E : List Nat) (m : Nat) :
    (E.take m ++ List.replicate (m - E.length) 0).sum = (E.take m).sum := by
  rw [List.sum_append, list_sum_replicate_nat]
  simp

theorem filter_pad {E : List Nat} (hpos : ∀ x ∈ E, 1 ≤ x) (m : Nat) :
    (E.take m ++ List.replicate (m - E.length) 0).filter (fun x => decide (1 ≤ x)) = E.take m := by
  rw [List.filter_append, List.filter_eq_self.mpr
    (fun x hx => by simpa using hpos x (List.mem_of_mem_take hx))]
  have h : (List.replicate (m - E.length) 0).filter (fun x => decide (1 ≤ x)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    rw [List.eq_of_mem_replicate hx]
    simp
  rw [h, List.append_nil]

/-! ## The maps -/

/-- The single odd part size `o = a + 1 − V₁`. -/
def eulerO (y : Nat × List Nat × List Nat) : Nat := y.1 + 1 - y.2.2.headD 0

/-- The even parts `(U_i − o)_{>0} ++ V`. -/
def eulerE (y : Nat × List Nat × List Nat) : List Nat :=
  (y.2.1.map (· - eulerO y)).filter (fun x => decide (1 ≤ x)) ++ y.2.2

/-- `(a, U, V) ↦` the partition with `ℓ(U)` parts `o` and even parts `eulerE`. -/
def eulerTo (y : Nat × List Nat × List Nat) : List Nat :=
  mergeDesc (List.replicate y.2.1.length (eulerO y)) (eulerE y)

/-- The inverse map. -/
def eulerFrom (l : List Nat) : Nat × List Nat × List Nat :=
  ((l.filter (fun x => x % 2 == 1)).headD 0 - 1 +
      ((l.filter (fun x => x % 2 == 0)).drop (l.filter (fun x => x % 2 == 1)).length).headD 0,
    ((l.filter (fun x => x % 2 == 0)).take (l.filter (fun x => x % 2 == 1)).length ++
      List.replicate ((l.filter (fun x => x % 2 == 1)).length -
        (l.filter (fun x => x % 2 == 0)).length) 0).map
        (· + (l.filter (fun x => x % 2 == 1)).headD 0),
    (l.filter (fun x => x % 2 == 0)).drop (l.filter (fun x => x % 2 == 1)).length)

theorem filter_odd_merge {o m : Nat} {E : List Nat} (ho : o % 2 = 1) (hE : ∀ x ∈ E, x % 2 = 0) :
    (mergeDesc (List.replicate m o) E).filter (fun x => x % 2 == 1) = List.replicate m o :=
  filter_mergeDesc_left
    (fun x hx => by rw [List.eq_of_mem_replicate hx]; simp [ho])
    (fun x hx => by have := hE x hx; simp; omega)

theorem filter_even_merge {o m : Nat} {E : List Nat} (ho : o % 2 = 1) (hE : ∀ x ∈ E, x % 2 = 0) :
    (mergeDesc (List.replicate m o) E).filter (fun x => x % 2 == 0) = E :=
  filter_mergeDesc_right
    (fun x hx => by rw [List.eq_of_mem_replicate hx]; simp [ho])
    (fun x hx => by have := hE x hx; simp [this])

/-! ## The bijection -/

theorem euler_to_mem {c : Nat} {y : Nat × List Nat × List Nat} (hy : y ∈ colList c) :
    eulerTo y ∈ (allParts c).filter oneOddSize ∧ eulerFrom (eulerTo y) = y := by
  obtain ⟨a, U, V⟩ := y
  rw [mem_colList] at hy
  obtain ⟨hae, hac, hu1, hu2, hUpw, hUall, hVpw, hVall, hsum⟩ := hy
  have hv1 : V.headD 0 ≤ a ∧ V.headD 0 % 2 = 0 := by
    rcases headD_eq_zero_or_mem V with h | h
    · rw [h]; omega
    · exact ⟨(hVall _ h).2.2, (hVall _ h).2.1⟩
  have hVle : ∀ x ∈ V, x ≤ V.headD 0 := fun x hx => le_headD_of_mem hVpw hx
  have hVpos : V ≠ [] → 2 ≤ V.headD 0 := by
    intro hV
    obtain ⟨v, vs, rfl⟩ := List.exists_cons_of_ne_nil hV
    have := hVall v (by simp)
    simp only [List.headD_cons]
    omega
  have hoeq : eulerO (a, U, V) = a + 1 - V.headD 0 := rfl
  have hUne : U ≠ [] := by
    rintro rfl
    simp at hu1
  have hm : 1 ≤ U.length := List.length_pos_iff.mpr hUne
  -- `X = U − o`
  have hXmem : ∀ x ∈ U.map (· - eulerO (a, U, V)),
      V.headD 0 ≤ x ∧ x % 2 = 0 := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    have := hUall u hu
    rw [hoeq]
    omega
  have hXpw : (U.map (· - eulerO (a, U, V))).Pairwise (· ≥ ·) :=
    pairwise_map_mono hUpw _ (fun x y h => by omega)
  have hXsum : (U.map (· - eulerO (a, U, V))).sum + eulerO (a, U, V) * U.length = U.sum :=
    sum_map_sub_const (fun x hx => by have := hUall x hx; rw [hoeq]; omega)
  have hXlen : (U.map (· - eulerO (a, U, V))).length = U.length := List.length_map _
  have hEeq : eulerE (a, U, V) =
      (U.map (· - eulerO (a, U, V))).filter (fun x => decide (1 ≤ x)) ++ V := rfl
  have hEmem : ∀ x ∈ eulerE (a, U, V), x % 2 = 0 ∧ 1 ≤ x ∧ x ≤ U.sum + V.sum := by
    intro x hx
    rw [hEeq] at hx
    rcases List.mem_append.mp hx with h | h
    · rw [List.mem_filter] at h
      have := hXmem x h.1
      have hle : x ≤ (U.map (· - eulerO (a, U, V))).sum := sum_ge_mem h.1
      simp only [decide_eq_true_eq] at h
      omega
    · have := hVall x h
      have := sum_ge_mem h
      omega
  have hEpw : (eulerE (a, U, V)).Pairwise (· ≥ ·) := by
    rw [hEeq, List.pairwise_append]
    refine ⟨hXpw.filter _, hVpw, ?_⟩
    intro x hx y hy
    have := hXmem x (List.mem_filter.mp hx).1
    have := hVle y hy
    omega
  have hEsum : (eulerE (a, U, V)).sum = (U.map (· - eulerO (a, U, V))).sum + V.sum := by
    rw [hEeq, List.sum_append, sum_filter_pos]
  have hodd : eulerO (a, U, V) % 2 = 1 ∧ 1 ≤ eulerO (a, U, V) := by rw [hoeq]; omega
  have hEeven : ∀ x ∈ eulerE (a, U, V), x % 2 = 0 := fun x hx => (hEmem x hx).1
  have hlam : eulerTo (a, U, V) =
      mergeDesc (List.replicate U.length (eulerO (a, U, V))) (eulerE (a, U, V)) := rfl
  have hfo := filter_odd_merge (m := U.length) hodd.1 hEeven
  have hfe := filter_even_merge (m := U.length) hodd.1 hEeven
  rw [hlam]
  refine ⟨?_, ?_⟩
  · rw [List.mem_filter, mem_allParts, oneOddSize_eq_true]
    refine ⟨⟨pairwise_mergeDesc (List.pairwise_replicate.mpr (Or.inr (Nat.le_refl _))) hEpw,
      ?_, ?_⟩, ⟨_, _, hm, hfo⟩⟩
    · intro x hx
      rcases mem_mergeDesc.mp hx with h | h
      · rw [List.eq_of_mem_replicate h]; exact hodd.2
      · exact (hEmem x h).2.1
    · rw [mergeDesc_sum, list_sum_replicate_nat, hEsum]
      have := Nat.mul_comm U.length (eulerO (a, U, V))
      omega
  · obtain ⟨hdrop, hpad⟩ := pad_drop (V := V) hXlen hXpw
      (fun hV x hx => by have := hXmem x hx; have := hVpos hV; omega)
    rw [← hEeq] at hdrop hpad
    simp only [eulerFrom, hfo, hfe, List.length_replicate, headD_replicate hm, hdrop, hpad,
      Prod.mk.injEq]
    refine ⟨by omega, ?_, trivial⟩
    rw [List.map_map]
    conv_rhs => rw [← List.map_id U]
    apply List.map_congr_left
    intro x hx
    have := hUall x hx
    simp only [Function.comp_apply, id]
    omega

theorem euler_from_mem {c : Nat} {l : List Nat} (hl : l ∈ (allParts c).filter oneOddSize) :
    eulerFrom l ∈ colList c ∧ eulerTo (eulerFrom l) = l := by
  rw [List.mem_filter, mem_allParts, oneOddSize_eq_true] at hl
  obtain ⟨⟨hpw, hpos, hsum⟩, o, m, hm, hO⟩ := hl
  have hpart : ∀ x ∈ l, ((x % 2 == 1) = true ∧ (x % 2 == 0) = false) ∨
      ((x % 2 == 1) = false ∧ (x % 2 == 0) = true) := by
    intro x _
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
  have hmerge := mergeDesc_filter hpw hpart
  rw [hO] at hmerge
  have hoodd : o % 2 = 1 ∧ 1 ≤ o := by
    have hmem : o ∈ l.filter (fun x => x % 2 == 1) := by
      rw [hO]
      exact List.mem_replicate.mpr ⟨by omega, rfl⟩
    rw [List.mem_filter] at hmem
    have := hpos o hmem.1
    simp only [beq_iff_eq] at hmem
    exact ⟨hmem.2, this⟩
  have hEmem : ∀ x ∈ l.filter (fun x => x % 2 == 0), x % 2 = 0 ∧ 1 ≤ x := by
    intro x hx
    rw [List.mem_filter] at hx
    simp only [beq_iff_eq] at hx
    exact ⟨hx.2, hpos x hx.1⟩
  have hEpw : (l.filter (fun x => x % 2 == 0)).Pairwise (· ≥ ·) := hpw.filter _
  have hcsum : m * o + (l.filter (fun x => x % 2 == 0)).sum = c := by
    have h := congrArg List.sum hmerge
    rw [mergeDesc_sum, list_sum_replicate_nat] at h
    omega
  have hfrom : eulerFrom l =
      (o - 1 + ((l.filter (fun x => x % 2 == 0)).drop m).headD 0,
        ((l.filter (fun x => x % 2 == 0)).take m ++
          List.replicate (m - (l.filter (fun x => x % 2 == 0)).length) 0).map (· + o),
        (l.filter (fun x => x % 2 == 0)).drop m) := by
    simp only [eulerFrom, hO, List.length_replicate, headD_replicate hm]
  rw [hfrom]
  generalize hE : l.filter (fun x => x % 2 == 0) = E at hEmem hEpw hcsum hmerge
  -- facts on `P = pad(E)`, `V = E.drop m`
  have hPlen := length_pad E m
  have hPpw := pairwise_pad hEpw m
  have hPge : ∀ p ∈ E.take m ++ List.replicate (m - E.length) 0, (E.drop m).headD 0 ≤ p :=
    fun p hp => pad_ge_headD_drop hEpw hp
  have hPeven : ∀ p ∈ E.take m ++ List.replicate (m - E.length) 0, p % 2 = 0 := by
    intro p hp
    rcases mem_pad hp with h | h
    · exact (hEmem p h).1
    · rw [h.1]
  have hPsum := sum_pad E m
  have hTD := sum_take_add_sum_drop E m
  have hVsub : ∀ x ∈ E.drop m, x ∈ E := fun x hx => List.mem_of_mem_drop hx
  have hVpw : (E.drop m).Pairwise (· ≥ ·) := hEpw.sublist (List.drop_sublist _ _)
  have hv1 : (E.drop m).headD 0 % 2 = 0 ∧ (E.drop m).headD 0 ≤ (E.drop m).sum := by
    rcases headD_eq_zero_or_mem (E.drop m) with h | h
    · rw [h]; omega
    · exact ⟨(hEmem _ (hVsub _ h)).1, sum_ge_mem h⟩
  have hUsum := sum_map_add_const (E.take m ++ List.replicate (m - E.length) 0) o
  rw [hPlen] at hUsum
  have hoo : o ≤ m * o := Nat.le_mul_of_pos_left o (by omega)
  have hmo := Nat.mul_comm m o
  have hUne : ∃ u, u ∈ (E.take m ++ List.replicate (m - E.length) 0).map (· + o) := by
    have : ((E.take m ++ List.replicate (m - E.length) 0).map (· + o)).length = m := by
      rw [List.length_map, hPlen]
    exact List.exists_mem_of_length_pos (by omega)
  refine ⟨?_, ?_⟩
  · rw [mem_colList]
    obtain ⟨u, hu⟩ := hUne
    have hu' : o - 1 + (E.drop m).headD 0 + 1 ≤ u := by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
      have := hPge p hp
      omega
    have hule := sum_ge_mem hu
    refine ⟨by omega, by omega, by omega, by omega,
      pairwise_map_mono hPpw _ (fun x y h => by omega), ?_, hVpw, ?_, by omega⟩
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have := hPge p hp
      have := hPeven p hp
      omega
    · intro x hx
      have := hEmem x (hVsub x hx)
      have := le_headD_of_mem hVpw hx
      omega
  · have hoE : eulerO (o - 1 + (E.drop m).headD 0,
        (E.take m ++ List.replicate (m - E.length) 0).map (· + o), E.drop m) = o := by
      unfold eulerO
      dsimp only
      omega
    have hEpos : ∀ x ∈ E, 1 ≤ x := fun x hx => (hEmem x hx).2
    unfold eulerTo eulerE
    rw [hoE]
    dsimp only
    rw [List.length_map, hPlen, List.map_map]
    have hid : ((· - o) ∘ (· + o)) = (id : Nat → Nat) := by
      funext x
      simp
    rw [hid, List.map_id, filter_pad hEpos, List.take_append_drop]
    exact hmerge

theorem Ccol_eq_Ccount_of_bij (c : Nat) : Ccol c = Ccount c := by
  rw [← length_colList]
  unfold Ccount
  apply length_eq_of_bij eulerTo eulerFrom (nodup_colList c) ((nodup_allParts c).filter _)
  · intro y hy; exact (euler_to_mem hy).1
  · intro l hl; exact (euler_from_mem hl).1
  · intro y hy; exact (euler_to_mem hy).2
  · intro l hl; exact (euler_from_mem hl).2

end OddPartHooksQuZangConjectureFails.CompB
