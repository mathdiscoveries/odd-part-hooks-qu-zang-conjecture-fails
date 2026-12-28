/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.SpecDefsRec
public import OddPartHooksQuZangConjectureFails.SpecExport
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The endpoint recurrences compute the enumerative definitions (`CompDRec`)

The archived checker `verify_marked_positive.c` evaluates `b(H, H + c)` through the coefficient
recurrences of `compute_img01_gmp` and `img01_eval`, frozen loop for loop in `SpecDefsRec`.
This file proves, in the pure kernel, that every recurrence computes its enumerative twin:

- `pArr m s = p(s)` for `s ≤ m`, and `altArr s s = Σ_{ν ⊢ s} (−1)^{ℓ(ν)} = p(s) − 2(T(s) − 2F(s))`:
  a partition with parts `≤ m` is `k` copies of `m` followed by a partition with parts `≤ m − 1`
  (`partsList_split`), which is the pass `f[n] += f[n − m]` (or `−=` with the sign `(−1)^k`);
- `O(s) = T(s) − 2F(s)` and `L(s) = Σ τ(j) p(s − j) = T(s)`;
- `C(c) = Σ_{2s < c} p(s) d_odd(c − 2s)`: a partition with one odd part size is its doubled even
  part `2μ` (`μ ⊢ s`) merged with `t` copies of an odd divisor `a` of `c − 2s`;
- `R_ε(c)`: column `j = 2u` or `2u + 1` of `Rrow` is `x^{j−1} W_u(x) S_{u,e}(x)`, where `W_u`
  counts odd parts `≤ 2u − 1` and `S_{u,e}` counts even parts `≥ 2u` with length `≡ e`; exactly
  `ℓ` such parts are `2u + 2y_t` with `y` in the box `boxGen ℓ`, and `invArr ℓ` is the box count
  by the Pascal recurrence `boxFPS_pascal2`;
- hence `img01 H c = b(H, H + c)` for `H ≥ max(c, 1)` (with Theorem `thm:compB`), the Boolean
  `endpointCheck c` is equivalent to `CompDEndpointAt c`, and the nineteen signs `1 ≤ c ≤ 19`
  follow by kernel evaluation (`c = 0` is trivial).

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace OddPartHooksQuZangConjectureFails.CompDRec

open OddPartHooksQuZangConjectureFails
open OddPartHooksQuZangConjectureFails.Core
open OddPartHooksQuZangConjectureFails.Series
open OddPartHooksQuZangConjectureFails.CompB

/-! ## Bridges from the frozen `Spec` twins to the library definitions -/

theorem rec_partsGen_eq : ∀ f n m, Spec.partsGen f n m = partsGen f n m
  | f, 0, _ => by cases f <;> rfl
  | 0, _ + 1, _ => rfl
  | f + 1, n + 1, m => by
    unfold Spec.partsGen partsGen
    congr 1
    funext a
    rw [rec_partsGen_eq f (n + 1 - a) a]

theorem rec_allParts_lib (s : Nat) : Spec.allParts s = allParts s :=
  rec_partsGen_eq s s s

theorem rec_allParts_parts (s : Nat) : allParts s = partsList (fun _ => true) s s s := by
  unfold allParts
  rw [partsGen_eq_partsList]

theorem rec_pcount_lib (s : Nat) : Spec.pcount s = pcount s := by
  unfold Spec.pcount pcount
  rw [rec_allParts_lib]

theorem rec_Ccount_lib (c : Nat) : Spec.Ccount c = Ccount c := by
  unfold Spec.Ccount Ccount
  rw [rec_allParts_lib]
  rfl

/-! ## Weighted sums over partitions and the largest-part split -/

/-- `Σ g(l)` over the partitions `l` of `n` whose parts satisfy `P`. -/
def wsum (P : Nat → Bool) (g : List Nat → Int) (n : Nat) : Int :=
  ((partsList P n n n).map g).sum

theorem rec_sum_map_one {α : Type} (l : List α) : (l.map (fun _ => (1 : Int))).sum = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
    push_cast
    ring

theorem wsum_one (P : Nat → Bool) (n : Nat) :
    wsum P (fun _ => 1) n = ((partsList P n n n).length : Int) :=
  rec_sum_map_one _

theorem partsList_perm_of_eqOn {P Q : Nat → Bool} {n : Nat}
    (h : ∀ a, 1 ≤ a → a ≤ n → P a = Q a) :
    (partsList P n n n).Perm (partsList Q n n n) := by
  refine (List.perm_ext_iff_of_nodup (nodup_partsList _ _ _ _) (nodup_partsList _ _ _ _)).mpr ?_
  intro l
  rw [mem_partsList_top, mem_partsList_top]
  constructor
  · rintro ⟨hpw, hall, hsum⟩
    refine ⟨hpw, fun a ha => ⟨(hall a ha).1, ?_⟩, hsum⟩
    have han : a ≤ n := by rw [← hsum]; exact sum_ge_mem ha
    rw [← h a (hall a ha).1 han]
    exact (hall a ha).2
  · rintro ⟨hpw, hall, hsum⟩
    refine ⟨hpw, fun a ha => ⟨(hall a ha).1, ?_⟩, hsum⟩
    have han : a ≤ n := by rw [← hsum]; exact sum_ge_mem ha
    rw [h a (hall a ha).1 han]
    exact (hall a ha).2

theorem wsum_congr {P Q : Nat → Bool} {n : Nat} (h : ∀ a, 1 ≤ a → a ≤ n → P a = Q a)
    (g : List Nat → Int) : wsum P g n = wsum Q g n :=
  ((partsList_perm_of_eqOn h).map g).sum_eq

theorem wsum_of_false {P : Nat → Bool} (hP : ∀ a, 1 ≤ a → P a = false) (g : List Nat → Int)
    (n : Nat) : wsum P g n = if n = 0 then g [] else 0 := by
  unfold wsum
  cases n with
  | zero => simp [partsList]
  | succ n =>
    have hnil : partsList P (n + 1) (n + 1) (n + 1) = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro l hl
      rcases mem_partsList_top.mp hl with ⟨_, hall, hsum⟩
      cases l with
      | nil => simp at hsum
      | cons x t =>
        have hx := hall x (by simp)
        rw [hP x hx.1] at hx
        exact Bool.false_ne_true hx.2
    simp [hnil]

theorem rec_sum_map_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → Int) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- A weakly decreasing list with entries `≤ a` is its copies of `a` followed by the rest. -/
theorem eq_replicate_count_append {a : Nat} : ∀ {l : List Nat}, l.Pairwise (· ≥ ·) →
    (∀ x ∈ l, x ≤ a) → l = List.replicate (l.count a) a ++ l.filter (fun x => x != a)
  | [], _, _ => rfl
  | x :: t, hpw, hle => by
    rcases pairwise_ge_cons.mp hpw with ⟨hxt, hpw'⟩
    have ih := eq_replicate_count_append hpw' (fun y hy => hle y (List.mem_cons_of_mem x hy))
    by_cases hxa : x = a
    · subst hxa
      rw [List.count_cons_self, List.replicate_succ, List.filter_cons_of_neg (by simp),
        List.cons_append, ← ih]
    · have hlt : x < a := lt_of_le_of_ne (hle x (by simp)) hxa
      have hcount : (x :: t).count a = 0 := by
        rw [List.count_eq_zero]
        intro hm
        rcases List.mem_cons.mp hm with h | h
        · exact hxa h.symm
        · have := hxt a h
          omega
      have hfilt : (x :: t).filter (fun y => y != a) = x :: t := by
        rw [List.filter_eq_self]
        intro y hy
        rcases List.mem_cons.mp hy with h | h
        · subst h
          simpa using hxa
        · have := hxt y h
          simp only [bne_iff_ne, ne_eq]
          omega
      rw [hcount, hfilt]
      rfl

/-- **Largest-part split.** If `a` is the largest admissible part, the partitions of `n` into
admissible parts are `k` copies of `a` followed by a partition of `n − k a` avoiding `a`. -/
theorem partsList_split {P : Nat → Bool} {a : Nat} (ha : 1 ≤ a) (hPa : P a = true)
    (hmax : ∀ x, P x = true → x ≤ a) (n : Nat) :
    (partsList P n n n).Perm ((List.range (n / a + 1)).flatMap (fun k =>
      (partsList (fun x => P x && x != a) (n - k * a) (n - k * a) (n - k * a)).map
        (fun l => List.replicate k a ++ l))) := by
  refine (List.perm_ext_iff_of_nodup (nodup_partsList _ _ _ _) ?_).mpr ?_
  · refine nodup_flatMap_of_tag (fun l => l.count a) List.nodup_range ?_ ?_
    · intro k _
      exact (nodup_partsList _ _ _ _).map (fun x y hxy => List.append_cancel_left hxy)
    · intro k _ l hl
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
      rcases mem_partsList_top.mp hl' with ⟨_, hall, _⟩
      have h0 : l'.count a = 0 := by
        rw [List.count_eq_zero]
        intro hm
        have := (hall a hm).2
        simp at this
      simp only [List.count_append, List.count_replicate_self, h0, Nat.add_zero]
  · intro l
    rw [mem_partsList_top, List.mem_flatMap]
    constructor
    · rintro ⟨hpw, hall, hsum⟩
      have hle : ∀ x ∈ l, x ≤ a := fun x hx => hmax x (hall x hx).2
      have hdec := eq_replicate_count_append hpw hle
      have hsum' : l.count a * a + (l.filter (fun x => x != a)).sum = n := by
        rw [← hsum]
        conv_rhs => rw [hdec]
        rw [List.sum_append, list_sum_replicate_nat]
      refine ⟨l.count a, List.mem_range.mpr ?_, List.mem_map.mpr ⟨l.filter (fun x => x != a), ?_,
        hdec.symm⟩⟩
      · have : l.count a ≤ n / a := (Nat.le_div_iff_mul_le ha).mpr (by omega)
        omega
      · rw [mem_partsList_top]
        refine ⟨hpw.filter _, fun x hx => ?_, by omega⟩
        rcases List.mem_filter.mp hx with ⟨hxl, hxa⟩
        refine ⟨(hall x hxl).1, ?_⟩
        rw [(hall x hxl).2, hxa]
        rfl
    · rintro ⟨k, hk, hl⟩
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
      rcases mem_partsList_top.mp hl' with ⟨hpw, hall, hsum⟩
      have hka : k * a ≤ n := by
        have h1 := Nat.div_mul_le_self n a
        have hk' : k ≤ n / a := by have := List.mem_range.mp hk; omega
        exact le_trans (Nat.mul_le_mul_right a hk') h1
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨List.pairwise_replicate.mpr (Or.inr (le_refl a)), hpw, ?_⟩
        intro x hx y hy
        rw [List.eq_of_mem_replicate hx]
        have := (hall y hy).2
        simp only [Bool.and_eq_true] at this
        exact hmax y this.1
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · rw [List.eq_of_mem_replicate hx]
          exact ⟨ha, hPa⟩
        · have := hall x hx
          simp only [Bool.and_eq_true] at this
          exact ⟨this.1, this.2.1⟩
      · rw [List.sum_append, list_sum_replicate_nat, hsum]
        omega

/-- The weighted form of the largest-part split. -/
theorem wsum_split {P : Nat → Bool} {a : Nat} (ha : 1 ≤ a) (hPa : P a = true)
    (hmax : ∀ x, P x = true → x ≤ a) (g : List Nat → Int) (n : Nat) :
    wsum P g n = ((List.range (n / a + 1)).map (fun k =>
      wsum (fun x => P x && x != a) (fun l => g (List.replicate k a ++ l)) (n - k * a))).sum := by
  unfold wsum
  rw [((partsList_split ha hPa hmax n).map g).sum_eq, rec_sum_map_flatMap]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [List.map_map]
  rfl

/-! ## `p_arr` and `alt_arr` -/

theorem leB_succ (m : Nat) :
    (fun x => decide (x ≤ m + 1) && x != m + 1) = (fun x => decide (x ≤ m)) := by
  funext x
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  constructor <;> intro h <;> omega

theorem pArr_eq_wsum (m : Nat) : Spec.pArr m = wsum (fun x => decide (x ≤ m)) (fun _ => 1) := by
  induction m with
  | zero =>
    funext n
    rw [wsum_of_false (P := fun x => decide (x ≤ 0)) (fun a ha => by simp; omega)]
    simp [Spec.pArr, Spec.unitSer]
  | succ m ih =>
    funext n
    rw [wsum_split (P := fun x => decide (x ≤ m + 1)) (a := m + 1) (by omega) (by simp)
      (fun x hx => by simpa using hx), leB_succ]
    show Spec.divX (m + 1) (Spec.pArr m) n = _
    rw [ih]
    rfl

theorem pArr_eq_pcount (m s : Nat) (hs : s ≤ m) : Spec.pArr m s = (Spec.pcount s : Int) := by
  rw [pArr_eq_wsum, wsum_congr (Q := fun _ => true) (fun a _ ha => by simp; omega), wsum_one,
    rec_pcount_lib]
  unfold pcount
  rw [rec_allParts_parts]

/-- `(−1)^{ℓ(l)}`. -/
def sgnL (l : List Nat) : Int := if l.length % 2 = 0 then 1 else -1

theorem sgnL_replicate_append (k a : Nat) (l : List Nat) :
    sgnL (List.replicate k a ++ l) = if k % 2 = 0 then sgnL l else -sgnL l := by
  unfold sgnL
  rw [List.length_append, List.length_replicate]
  split_ifs <;> omega

theorem rec_sum_map_neg {α : Type} (l : List α) (f : α → Int) :
    (l.map (fun x => -f x)).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem wsum_sgn_shift (P : Nat → Bool) (k a n : Nat) :
    wsum P (fun l => sgnL (List.replicate k a ++ l)) n =
      if k % 2 = 0 then wsum P sgnL n else -wsum P sgnL n := by
  unfold wsum
  by_cases hk : k % 2 = 0
  · simp only [sgnL_replicate_append, hk, ↓reduceIte]
  · simp only [sgnL_replicate_append, hk, ↓reduceIte]
    exact rec_sum_map_neg _ _

theorem altArr_eq_wsum (m : Nat) : Spec.altArr m = wsum (fun x => decide (x ≤ m)) sgnL := by
  induction m with
  | zero =>
    funext n
    rw [wsum_of_false (P := fun x => decide (x ≤ 0)) (fun a ha => by simp; omega)]
    simp [Spec.altArr, Spec.unitSer, sgnL]
  | succ m ih =>
    funext n
    rw [wsum_split (P := fun x => decide (x ≤ m + 1)) (a := m + 1) (by omega) (by simp)
      (fun x hx => by simpa using hx), leB_succ]
    show Spec.divXNeg (m + 1) (Spec.altArr m) n = _
    rw [ih]
    unfold Spec.divXNeg
    congr 1
    apply List.map_congr_left
    intro k _
    rw [wsum_sgn_shift]

theorem rec_sum_sgnL (L : List (List Nat)) :
    (L.map sgnL).sum = (L.length : Int) - 2 * ((((L.map List.length).sum : Nat) : Int) -
      2 * (((L.map (fun ν => ν.length / 2)).sum : Nat) : Int)) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    unfold sgnL
    push_cast
    split_ifs with h <;> omega

theorem altArr_eq_count (s : Nat) :
    Spec.altArr s s = (Spec.pcount s : Int) - 2 * ((Spec.Tcount s : Int) -
      2 * (Spec.Fcount s : Int)) := by
  rw [altArr_eq_wsum, wsum_congr (Q := fun _ => true) (fun a _ ha => by simp; omega)]
  unfold wsum Spec.pcount Spec.Tcount Spec.Fcount
  rw [rec_allParts_lib, rec_allParts_parts, rec_sum_sgnL]

theorem oArr_eq_count (s : Nat) :
    Spec.oArr s = (Spec.Tcount s : Int) - 2 * (Spec.Fcount s : Int) := by
  unfold Spec.oArr
  rw [pArr_eq_pcount s s le_rfl, altArr_eq_count]
  omega

theorem lArr_eq_count (s : Nat) : Spec.lArr s = (Spec.Tcount s : Int) := by
  rw [Spec.Tcount_eq_sum_tau]
  unfold Spec.lArr Spec.tauConv
  rw [cast_sum_map]
  congr 1
  apply List.map_congr_left
  intro j _
  rw [pArr_eq_pcount s (s - j) (Nat.sub_le s j)]
  push_cast
  rfl

/-! ## `C_arr`: partitions with a single odd part size -/

/-- The odd divisors of `N` (the list counted by `doddL`). -/
def oddDivs (N : Nat) : List Nat := (List.range' 1 N).filter (fun d => d % 2 == 1 && N % d == 0)

theorem mem_oddDivs {N d : Nat} : d ∈ oddDivs N ↔ 1 ≤ d ∧ d ≤ N ∧ d % 2 = 1 ∧ N % d = 0 := by
  unfold oddDivs
  rw [List.mem_filter, List.mem_range'_1]
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, by omega, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, by omega⟩, h3, h4⟩

theorem nodup_oddDivs (N : Nat) : (oddDivs N).Nodup :=
  (List.nodup_range').filter _

/-- The triples `(s, μ, a)`: `2s < c`, `μ ⊢ s`, `a` an odd divisor of `c − 2s`. -/
def cTriples (c : Nat) : List (Nat × List Nat × Nat) :=
  (List.range ((c + 1) / 2)).flatMap (fun s =>
    (allParts s).flatMap (fun μ => (oddDivs (c - 2 * s)).map (fun a => (s, μ, a))))

theorem mem_cTriples {c : Nat} {y : Nat × List Nat × Nat} :
    y ∈ cTriples c ↔ y.1 < (c + 1) / 2 ∧ y.2.1 ∈ allParts y.1 ∧ y.2.2 ∈ oddDivs (c - 2 * y.1) := by
  obtain ⟨s, μ, a⟩ := y
  constructor
  · intro h
    obtain ⟨s', hs', h⟩ := List.mem_flatMap.mp h
    obtain ⟨μ', hμ', h⟩ := List.mem_flatMap.mp h
    obtain ⟨a', ha', h⟩ := List.mem_map.mp h
    cases h
    exact ⟨List.mem_range.mp hs', hμ', ha'⟩
  · rintro ⟨hs, hμ, ha⟩
    exact List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs,
      List.mem_flatMap.mpr ⟨μ, hμ, List.mem_map.mpr ⟨a, ha, rfl⟩⟩⟩

theorem nodup_cTriples (c : Nat) : (cTriples c).Nodup := by
  unfold cTriples
  refine nodup_flatMap_of_tag (fun y => y.1) List.nodup_range ?_ ?_
  · intro s _
    refine nodup_flatMap_of_tag (fun y => y.2.1) (nodup_allParts s) ?_ ?_
    · intro μ _
      exact (nodup_oddDivs _).map (fun x y h => by simpa using h)
    · intro μ _ y hy
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
      rfl
  · intro s _ y hy
    obtain ⟨μ, _, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
    rfl

theorem length_cTriples (c : Nat) : ((cTriples c).length : Int) = Spec.cArr c := by
  unfold cTriples Spec.cArr
  rw [List.length_flatMap, cast_sum_map]
  congr 1
  apply List.map_congr_left
  intro s _
  rw [List.length_flatMap]
  simp only [List.length_map]
  rw [list_sum_map_const, pArr_eq_pcount s s le_rfl, rec_pcount_lib]
  push_cast
  rfl

/-- The even parts. -/
def evenPart (ν : List Nat) : List Nat := ν.filter (fun x => x % 2 == 0)

/-- The odd parts. -/
def oddPart (ν : List Nat) : List Nat := ν.filter (fun x => x % 2 == 1)

/-- A partition with one odd part size, read as `(s, μ, a)`. -/
def toTriple (ν : List Nat) : Nat × List Nat × Nat :=
  (((evenPart ν).map (· / 2)).sum, (evenPart ν).map (· / 2), (oddPart ν).headD 0)

/-- The partition `2μ ∪ a^{(c − 2s)/a}`. -/
def ofTriple (c : Nat) (y : Nat × List Nat × Nat) : List Nat :=
  mergeDesc (y.2.1.map (2 * ·)) (List.replicate ((c - 2 * y.1) / y.2.2) y.2.2)

theorem rec_sum_map_half : ∀ {E : List Nat}, (∀ x ∈ E, x % 2 = 0) →
    2 * (E.map (· / 2)).sum = E.sum
  | [], _ => by simp
  | x :: t, h => by
    have hx := h x (by simp)
    have ih := rec_sum_map_half (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem rec_sum_map_double : ∀ (μ : List Nat), (μ.map (2 * ·)).sum = 2 * μ.sum
  | [] => by simp
  | x :: t => by
    have ih := rec_sum_map_double t
    simp only [List.map_cons, List.sum_cons]
    omega

theorem rec_map_double_half {E : List Nat} (h : ∀ x ∈ E, x % 2 = 0) :
    (E.map (· / 2)).map (2 * ·) = E := by
  rw [List.map_map]
  refine (List.map_congr_left (fun x hx => ?_)).trans (List.map_id E)
  have := h x hx
  show 2 * (x / 2) = x
  omega

theorem rec_map_half_double (μ : List Nat) : (μ.map (2 * ·)).map (· / 2) = μ := by
  rw [List.map_map]
  refine (List.map_congr_left (fun x _ => ?_)).trans (List.map_id μ)
  show 2 * x / 2 = x
  omega

theorem rec_not_even (x : Nat) : (!(x % 2 == 0)) = (x % 2 == 1) := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

theorem rec_sum_split (ν : List Nat) : (evenPart ν).sum + (oddPart ν).sum = ν.sum := by
  have h := sum_filter_add_sum_filter_not (l := ν) (fun x => x % 2 == 0)
  have hf : ν.filter (fun x => !(x % 2 == 0)) = oddPart ν := by
    unfold oddPart
    exact List.filter_congr (fun x _ => rec_not_even x)
  rw [hf] at h
  exact h

theorem toTriple_mem {c : Nat} {ν : List Nat} (hν : ν ∈ (allParts c).filter oneOddSize) :
    toTriple ν ∈ cTriples c := by
  rcases List.mem_filter.mp hν with ⟨hν, hone⟩
  rcases mem_allParts.mp hν with ⟨hpw, hpos, hsum⟩
  obtain ⟨o, m, hm, hrep⟩ := oneOddSize_eq_true.mp hone
  have hrep' : oddPart ν = List.replicate m o := hrep
  have hoν : o ∈ oddPart ν := by
    rw [hrep']
    exact List.mem_replicate.mpr ⟨by omega, rfl⟩
  have ho : o % 2 = 1 ∧ 1 ≤ o := by
    rcases List.mem_filter.mp hoν with ⟨hoν', hodd⟩
    exact ⟨by simpa using hodd, hpos o hoν'⟩
  have hE : ∀ x ∈ evenPart ν, x % 2 = 0 ∧ 1 ≤ x := by
    intro x hx
    rcases List.mem_filter.mp hx with ⟨hxν, hev⟩
    exact ⟨by simpa using hev, hpos x hxν⟩
  have hsplit := rec_sum_split ν
  rw [hrep', list_sum_replicate_nat, hsum] at hsplit
  have hhalf := rec_sum_map_half (E := evenPart ν) (fun x hx => (hE x hx).1)
  have hmo : 1 ≤ m * o := Nat.mul_pos hm ho.2
  have hom : o ≤ m * o := Nat.le_mul_of_pos_left o hm
  rw [mem_cTriples]
  refine ⟨?_, ?_, ?_⟩
  · show ((evenPart ν).map (· / 2)).sum < (c + 1) / 2
    omega
  · show (evenPart ν).map (· / 2) ∈ allParts ((evenPart ν).map (· / 2)).sum
    refine mem_allParts.mpr ⟨pairwise_map_mono (hpw.filter _) (· / 2) (fun x y h => by omega),
      fun x hx => ?_, rfl⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have := hE e he
    omega
  · show (oddPart ν).headD 0 ∈ oddDivs (c - 2 * ((evenPart ν).map (· / 2)).sum)
    rw [hrep', headD_replicate hm, mem_oddDivs]
    refine ⟨ho.2, by omega, ho.1, ?_⟩
    rw [show c - 2 * ((evenPart ν).map (· / 2)).sum = m * o by omega]
    exact Nat.mul_mod_left m o

theorem ofTriple_mem {c : Nat} {y : Nat × List Nat × Nat} (hy : y ∈ cTriples c) :
    ofTriple c y ∈ (allParts c).filter oneOddSize := by
  obtain ⟨s, μ, a⟩ := y
  obtain ⟨hs, hμ, ha⟩ := mem_cTriples.mp hy
  simp only at hs hμ ha
  rcases mem_oddDivs.mp ha with ⟨ha1, haN, haodd, hdvd⟩
  rcases mem_allParts.mp hμ with ⟨hpwμ, hposμ, hsumμ⟩
  have hta : (c - 2 * s) / a * a = c - 2 * s := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)
  have ht1 : 1 ≤ (c - 2 * s) / a := by
    rcases Nat.eq_zero_or_pos ((c - 2 * s) / a) with h | h
    · rw [h, Nat.zero_mul] at hta
      omega
    · exact h
  show mergeDesc (μ.map (2 * ·)) (List.replicate ((c - 2 * s) / a) a) ∈ _
  refine List.mem_filter.mpr ⟨mem_allParts.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · exact pairwise_mergeDesc (pairwise_map_mono hpwμ (2 * ·) (fun x y h => by omega))
      (List.pairwise_replicate.mpr (Or.inr (le_refl a)))
  · intro x hx
    rcases mem_mergeDesc.mp hx with hx | hx
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      have := hposμ w hw
      omega
    · rw [List.eq_of_mem_replicate hx]
      exact ha1
  · rw [mergeDesc_sum, rec_sum_map_double, list_sum_replicate_nat, hta, hsumμ]
    omega
  · rw [oneOddSize_eq_true]
    refine ⟨a, (c - 2 * s) / a, ht1, filter_mergeDesc_right ?_ ?_⟩
    · intro x hx
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
      simp only [beq_eq_false_iff_ne, ne_eq]
      omega
    · intro x hx
      rw [List.eq_of_mem_replicate hx]
      simpa using haodd

theorem ofTriple_toTriple {c : Nat} {ν : List Nat} (hν : ν ∈ (allParts c).filter oneOddSize) :
    ofTriple c (toTriple ν) = ν := by
  rcases List.mem_filter.mp hν with ⟨hν, hone⟩
  rcases mem_allParts.mp hν with ⟨hpw, hpos, hsum⟩
  obtain ⟨o, m, hm, hrep⟩ := oneOddSize_eq_true.mp hone
  have hrep' : oddPart ν = List.replicate m o := hrep
  have hoν : o ∈ oddPart ν := by
    rw [hrep']
    exact List.mem_replicate.mpr ⟨by omega, rfl⟩
  have ho1 : 1 ≤ o := hpos o (List.mem_filter.mp hoν).1
  have hE : ∀ x ∈ evenPart ν, x % 2 = 0 := by
    intro x hx
    simpa using (List.mem_filter.mp hx).2
  have hsplit := rec_sum_split ν
  rw [hrep', list_sum_replicate_nat, hsum] at hsplit
  have hhalf := rec_sum_map_half hE
  unfold ofTriple toTriple
  simp only
  rw [rec_map_double_half hE, hrep', headD_replicate hm,
    show c - 2 * ((evenPart ν).map (· / 2)).sum = m * o by omega,
    Nat.mul_div_cancel m (by omega), ← hrep']
  unfold evenPart oddPart
  refine mergeDesc_filter hpw (fun x _ => ?_)
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · left
    simp [h]
  · right
    simp [h]

theorem toTriple_ofTriple {c : Nat} {y : Nat × List Nat × Nat} (hy : y ∈ cTriples c) :
    toTriple (ofTriple c y) = y := by
  obtain ⟨s, μ, a⟩ := y
  obtain ⟨hs, hμ, ha⟩ := mem_cTriples.mp hy
  simp only at hs hμ ha
  rcases mem_oddDivs.mp ha with ⟨ha1, haN, haodd, hdvd⟩
  rcases mem_allParts.mp hμ with ⟨_, _, hsumμ⟩
  have hta : (c - 2 * s) / a * a = c - 2 * s := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdvd)
  have ht1 : 1 ≤ (c - 2 * s) / a := by
    rcases Nat.eq_zero_or_pos ((c - 2 * s) / a) with h | h
    · rw [h, Nat.zero_mul] at hta
      omega
    · exact h
  have hX : ∀ x ∈ μ.map (2 * ·), x % 2 = 0 := by
    intro x hx
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
    omega
  have heven : evenPart (ofTriple c (s, μ, a)) = μ.map (2 * ·) := by
    unfold evenPart ofTriple
    refine filter_mergeDesc_left (fun x hx => by simpa using hX x hx) (fun x hx => ?_)
    rw [List.eq_of_mem_replicate hx]
    simp only [beq_eq_false_iff_ne, ne_eq]
    omega
  have hodd : oddPart (ofTriple c (s, μ, a)) = List.replicate ((c - 2 * s) / a) a := by
    unfold oddPart ofTriple
    refine filter_mergeDesc_right (fun x hx => ?_) (fun x hx => ?_)
    · have := hX x hx
      simp only [beq_eq_false_iff_ne, ne_eq]
      omega
    · rw [List.eq_of_mem_replicate hx]
      simpa using haodd
  unfold toTriple
  rw [heven, hodd, rec_map_half_double, headD_replicate ht1, hsumμ]

theorem cArr_eq_count (c : Nat) : Spec.cArr c = (Spec.Ccount c : Int) := by
  rw [← length_cTriples, rec_Ccount_lib]
  congr 1
  unfold Ccount
  exact (length_eq_of_bij toTriple (ofTriple c) ((nodup_allParts c).filter _) (nodup_cTriples c)
    (fun ν h => toTriple_mem h) (fun y h => ofTriple_mem h) (fun ν h => ofTriple_toTriple h)
    (fun y h => toTriple_ofTriple h)).symm

/-! ## `R0_arr`, `R1_arr`: the first-row counts -/

theorem length_filter_all_eq (Q : Nat → Bool) (m : Nat) :
    ((allParts m).filter (fun w => w.all Q)).length = (partsList Q m m m).length := by
  refine nodup_length_eq_of_mem_iff ((nodup_allParts m).filter _) (nodup_partsList _ _ _ _) ?_
  intro l
  rw [List.mem_filter, mem_allParts, mem_partsList_top, List.all_eq_true]
  constructor
  · rintro ⟨⟨hpw, hpos, hsum⟩, hall⟩
    exact ⟨hpw, fun a ha => ⟨hpos a ha, hall a ha⟩, hsum⟩
  · rintro ⟨hpw, hall, hsum⟩
    exact ⟨⟨hpw, fun a ha => (hall a ha).1, hsum⟩, fun a ha => (hall a ha).2⟩

theorem wArr_eq_wsum (u : Nat) :
    Spec.wArr u = wsum (fun x => x % 2 == 1 && decide (x < 2 * u)) (fun _ => 1) := by
  induction u with
  | zero =>
    funext n
    rw [wsum_of_false (P := fun x => x % 2 == 1 && decide (x < 2 * 0)) (fun a _ => by simp)]
    simp [Spec.wArr, Spec.unitSer]
  | succ u ih =>
    funext n
    rw [wsum_split (P := fun x => x % 2 == 1 && decide (x < 2 * (u + 1))) (a := 2 * u + 1)
      (by omega)
      (by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega)
      (fun x hx => by simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx; omega)]
    have hP : (fun x => (x % 2 == 1 && decide (x < 2 * (u + 1))) && x != 2 * u + 1) =
        (fun x => x % 2 == 1 && decide (x < 2 * u)) := by
      funext x
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq]
      constructor <;> intro h <;> omega
    rw [hP]
    show Spec.divX (2 * u + 1) (Spec.wArr u) n = _
    rw [ih]
    rfl

/-- The odd-part counts of `Rrow` at columns `j = 2u` and `j = 2u + 1` are `W_u`. -/
theorem Wcount_eq (u m j : Nat) (hj : j = 2 * u ∨ j = 2 * u + 1) :
    (((Spec.allParts m).filter
      (fun w => w.all (fun x => x % 2 == 1 && decide (x < j)))).length : Int) = Spec.wArr u m := by
  have hQ : (fun x => x % 2 == 1 && decide (x < j)) =
      (fun x => x % 2 == 1 && decide (x < 2 * u)) := by
    funext x
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor <;> intro h <;> omega
  rw [wArr_eq_wsum, wsum_one, rec_allParts_lib, length_filter_all_eq, hQ]

/-- Partitions of `r` into even parts `≥ 2u` whose length is `≡ e (mod 2)`. -/
def Ecnt (u e r : Nat) : Nat :=
  ((allParts r).filter (fun l => l.all (fun x => x % 2 == 0 && decide (2 * u ≤ x)) &&
    l.length % 2 == e)).length

/-- Partitions of `r` into exactly `ℓ` even parts `≥ 2u`. -/
def Ncnt (u ℓ r : Nat) : Nat :=
  ((allParts r).filter (fun l => l.all (fun x => x % 2 == 0 && decide (2 * u ≤ x)) &&
    l.length == ℓ)).length

theorem Ec_even (u ε r : Nat) (hε : ε ≤ 1) :
    ((Spec.allParts r).filter (fun e => e.all (fun x => x % 2 == 0 && decide (2 * u ≤ x + 1)) &&
      (e.length + ε + 2 * u) % 2 == 0)).length = Ecnt u ε r := by
  rw [rec_allParts_lib]
  unfold Ecnt
  congr 1
  apply List.filter_congr
  intro l _
  have hp : (fun x => x % 2 == 0 && decide (2 * u ≤ x + 1)) =
      (fun x => x % 2 == 0 && decide (2 * u ≤ x)) := by
    funext x
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor <;> intro h <;> omega
  have hq : ((l.length + ε + 2 * u) % 2 == 0) = (l.length % 2 == ε) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    constructor <;> intro h <;> omega
  rw [hp, hq]

theorem Ec_odd (u ε r : Nat) (hε : ε ≤ 1) :
    ((Spec.allParts r).filter (fun e =>
      e.all (fun x => x % 2 == 0 && decide (2 * u + 1 ≤ x + 1)) &&
        (e.length + ε + (2 * u + 1)) % 2 == 0)).length = Ecnt u (1 - ε) r := by
  rw [rec_allParts_lib]
  unfold Ecnt
  congr 1
  apply List.filter_congr
  intro l _
  have hp : (fun x => x % 2 == 0 && decide (2 * u + 1 ≤ x + 1)) =
      (fun x => x % 2 == 0 && decide (2 * u ≤ x)) := by
    funext x
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor <;> intro h <;> omega
  have hq : ((l.length + ε + (2 * u + 1)) % 2 == 0) = (l.length % 2 == 1 - ε) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    constructor <;> intro h <;> omega
  rw [hp, hq]

theorem rec_length_filter_cons {α : Type} (q : α → Bool) (x : α) (L : List α) :
    (((x :: L).filter q).length : Int) = ((L.filter q).length : Int) + if q x = true then 1 else 0 := by
  rw [List.filter_cons]
  by_cases h : q x = true
  · simp [h]
  · simp [h]

theorem rec_sum_indicator (p : Bool) (v B : Nat) (hv : v ≤ B) :
    ∑ ℓ ∈ Finset.range (B + 1), (if (p && v == ℓ) = true then (1 : Int) else 0) =
      if p = true then 1 else 0 := by
  cases p
  · simp
  · simp only [Bool.true_and, beq_iff_eq]
    rw [Finset.sum_ite_eq]
    simp [show v < B + 1 by omega]

/-- Splitting a filtered count by the value of a bounded statistic `f`. -/
theorem length_filter_split {α : Type} (L : List α) (p : α → Bool) (f : α → Nat) (B : Nat)
    (hB : ∀ x ∈ L, f x ≤ B) :
    ((L.filter p).length : Int) =
      ∑ ℓ ∈ Finset.range (B + 1), ((L.filter (fun x => p x && f x == ℓ)).length : Int) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [rec_length_filter_cons, ih (fun y hy => hB y (List.mem_cons_of_mem x hy))]
    simp only [rec_length_filter_cons]
    rw [Finset.sum_add_distrib, rec_sum_indicator (p x) (f x) B (hB x (by simp))]

theorem rec_length_le {r : Nat} {l : List Nat} (hl : l ∈ allParts r) : l.length ≤ r := by
  rcases mem_allParts.mp hl with ⟨_, hpos, hsum⟩
  have := mul_length_le_sum (k := 1) hpos
  omega

theorem Ecnt_split (u e r : Nat) :
    (Ecnt u e r : Int) =
      ∑ ℓ ∈ Finset.range (r + 1), (if ℓ % 2 = e then (Ncnt u ℓ r : Int) else 0) := by
  unfold Ecnt
  rw [length_filter_split _ _ List.length r (fun l hl => rec_length_le hl)]
  apply Finset.sum_congr rfl
  intro ℓ _
  by_cases h : ℓ % 2 = e
  · rw [ite_eq_left h]
    unfold Ncnt
    congr 2
    apply List.filter_congr
    intro l _
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨hA, _⟩, hl⟩
      exact ⟨hA, hl⟩
    · rintro ⟨hA, hl⟩
      exact ⟨⟨hA, by omega⟩, hl⟩
  · rw [ite_eq_right h]
    have hnil : (allParts r).filter (fun l => (l.all (fun x => x % 2 == 0 && decide (2 * u ≤ x)) &&
        l.length % 2 == e) && l.length == ℓ) = [] := by
      rw [List.filter_eq_nil_iff]
      intro l _
      simp only [Bool.and_eq_true, beq_iff_eq]
      rintro ⟨⟨_, h2⟩, h3⟩
      omega
    rw [hnil]
    simp

/-- Nonincreasing `h`-tuples of naturals summing to `k`. -/
def Mbox (h k : Nat) : Nat := (boxGen h k k).length

theorem rec_sum_eq_affine {u : Nat} : ∀ {l : List Nat}, (∀ x ∈ l, x % 2 = 0 ∧ 2 * u ≤ x) →
    l.sum = 2 * (l.map (fun x => (x - 2 * u) / 2)).sum + 2 * (u * l.length)
  | [], _ => by simp
  | x :: t, h => by
    have hx := h x (by simp)
    have ih := rec_sum_eq_affine (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.sum_cons, List.map_cons, List.length_cons, Nat.mul_succ]
    omega

theorem rec_sum_map_affine (u : Nat) : ∀ (y : List Nat),
    (y.map (fun y => 2 * y + 2 * u)).sum = 2 * y.sum + 2 * (u * y.length)
  | [] => by simp
  | a :: t => by
    have ih := rec_sum_map_affine u t
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

theorem rec_all_even_ge {u : Nat} {l : List Nat} :
    l.all (fun x => x % 2 == 0 && decide (2 * u ≤ x)) = true ↔
      ∀ x ∈ l, x % 2 = 0 ∧ 2 * u ≤ x := by
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

/-- Exactly `ℓ` even parts `≥ 2u` are `2u + 2y_t` with `y` a nonincreasing `ℓ`-tuple. -/
theorem Ncnt_eq (u ℓ r : Nat) (hu : 1 ≤ u) :
    (Ncnt u ℓ r : Int) = if 2 * (u * ℓ) ≤ r ∧ r % 2 = 0 then
      (Mbox ℓ ((r - 2 * (u * ℓ)) / 2) : Int) else 0 := by
  split_ifs with h
  · congr 1
    unfold Ncnt Mbox
    refine length_eq_of_bij (fun l => l.map (fun x => (x - 2 * u) / 2))
      (fun y => y.map (fun y => 2 * y + 2 * u)) ((nodup_allParts r).filter _)
      (nodup_boxGen _ _ _) ?_ ?_ ?_ ?_
    · intro l hl
      rcases List.mem_filter.mp hl with ⟨hl, hq⟩
      rcases mem_allParts.mp hl with ⟨hpw, _, hsum⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hq
      have hE := rec_all_even_ge.mp hq.1
      have hs := rec_sum_eq_affine hE
      rw [hq.2, hsum] at hs
      have hsum' : (l.map (fun x => (x - 2 * u) / 2)).sum = (r - 2 * (u * ℓ)) / 2 := by omega
      rw [mem_boxGen]
      refine ⟨by rw [List.length_map, hq.2], pairwise_map_mono hpw _ (fun x y hxy => by omega),
        fun z hz => ?_, hsum'⟩
      rw [← hsum']
      exact sum_ge_mem hz
    · intro y hy
      rcases mem_boxGen.mp hy with ⟨hlen, hpw, _, hsum⟩
      refine List.mem_filter.mpr ⟨mem_allParts.mpr ⟨pairwise_map_mono hpw _
        (fun x y hxy => by omega), fun z hz => ?_, ?_⟩, ?_⟩
      · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
        omega
      · rw [rec_sum_map_affine, hsum, hlen]
        omega
      · simp only [Bool.and_eq_true, beq_iff_eq, List.length_map]
        refine ⟨rec_all_even_ge.mpr (fun z hz => ?_), hlen⟩
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
        omega
    · intro l hl
      rcases List.mem_filter.mp hl with ⟨_, hq⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hq
      have hE := rec_all_even_ge.mp hq.1
      rw [List.map_map]
      refine (List.map_congr_left (fun x hx => ?_)).trans (List.map_id l)
      have := hE x hx
      show 2 * ((x - 2 * u) / 2) + 2 * u = x
      omega
    · intro y _
      rw [List.map_map]
      refine (List.map_congr_left (fun x _ => ?_)).trans (List.map_id y)
      show (2 * x + 2 * u - 2 * u) / 2 = x
      omega
  · have hnil : (allParts r).filter (fun l => l.all (fun x => x % 2 == 0 && decide (2 * u ≤ x)) &&
        l.length == ℓ) = [] := by
      rw [List.filter_eq_nil_iff]
      intro l hl hq
      rcases mem_allParts.mp hl with ⟨_, _, hsum⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hq
      have hs := rec_sum_eq_affine (rec_all_even_ge.mp hq.1)
      rw [hq.2, hsum] at hs
      exact h ⟨by omega, by omega⟩
    unfold Ncnt
    rw [hnil]
    simp

theorem boxGen_length_eq {h d d' n : Nat} (hd : n ≤ d) (hd' : n ≤ d') :
    (boxGen h d n).length = (boxGen h d' n).length := by
  refine nodup_length_eq_of_mem_iff (nodup_boxGen _ _ _) (nodup_boxGen _ _ _) ?_
  intro xs
  rw [mem_boxGen, mem_boxGen]
  constructor
  · rintro ⟨hlen, hpw, _, hsum⟩
    refine ⟨hlen, hpw, fun x hx => ?_, hsum⟩
    have := sum_ge_mem hx
    omega
  · rintro ⟨hlen, hpw, _, hsum⟩
    refine ⟨hlen, hpw, fun x hx => ?_, hsum⟩
    have := sum_ge_mem hx
    omega

theorem Mbox_zero_right (h : Nat) : Mbox h 0 = 1 := by
  have h1 := congrFun (boxFPS_zero_right h) 0
  unfold boxFPS oneFPS at h1
  unfold Mbox
  simp at h1
  omega

/-- Pascal: the last entry is `0`, or subtract `1` from every entry. -/
theorem Mbox_succ (h k : Nat) :
    Mbox (h + 1) k = Mbox h k + if h + 1 ≤ k then Mbox (h + 1) (k - (h + 1)) else 0 := by
  cases k with
  | zero =>
    rw [Mbox_zero_right, Mbox_zero_right, ite_eq_right (show ¬ h + 1 ≤ 0 by omega)]
  | succ d =>
    have hp := congrFun (boxFPS_pascal2 h d) (d + 1)
    unfold boxFPS addFPS shiftFPS at hp
    dsimp only at hp
    unfold Mbox
    by_cases hk : h + 1 ≤ d + 1
    · rw [ite_eq_left hk] at hp ⊢
      rw [boxGen_length_eq (d := d + 1 - (h + 1)) (d' := d) le_rfl (by omega)]
      omega
    · rw [ite_eq_right hk] at hp ⊢
      omega

theorem divX_rec {a : Nat} (ha : 1 ≤ a) (f : Nat → Int) (n : Nat) :
    Spec.divX a f n = f n + if a ≤ n then Spec.divX a f (n - a) else 0 := by
  have key : ∀ N, ((List.range (N + 1)).map (fun j => f (n - j * a))).sum =
      f n + ((List.range N).map (fun j => f (n - a - j * a))).sum := by
    intro N
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [Nat.zero_mul, Nat.sub_zero]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]
    congr 1
    omega
  by_cases han : a ≤ n
  · rw [ite_eq_left han]
    unfold Spec.divX
    rw [Nat.div_eq_sub_div (by omega) han, key]
  · rw [ite_eq_right han]
    unfold Spec.divX
    rw [Nat.div_eq_of_lt (show n < a by omega)]
    simp

/-- `inv_q2` after the passes for `2, 4, …, 2ℓ` counts the box `boxGen ℓ` at half the weight. -/
theorem invArr_eq (l : Nat) :
    ∀ n, Spec.invArr l n = if n % 2 = 0 then (Mbox l (n / 2) : Int) else 0 := by
  induction l with
  | zero =>
    intro n
    show Spec.unitSer n = _
    unfold Spec.unitSer Mbox
    by_cases hn : n = 0
    · subst hn
      simp [boxGen]
    · by_cases he : n % 2 = 0
      · have h2 : n / 2 ≠ 0 := by omega
        simp [hn, he, boxGen, h2]
      · simp [hn, he]
  | succ l ih =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      have hdef : Spec.invArr (l + 1) = Spec.divX (2 * (l + 1)) (Spec.invArr l) := rfl
      rw [hdef, divX_rec (a := 2 * (l + 1)) (by omega), ← hdef, ih n]
      by_cases hn : 2 * (l + 1) ≤ n
      · rw [ite_eq_left hn, ihn (n - 2 * (l + 1)) (by omega)]
        by_cases he : n % 2 = 0
        · have he' : (n - 2 * (l + 1)) % 2 = 0 := by omega
          have hd : (n - 2 * (l + 1)) / 2 = n / 2 - (l + 1) := by omega
          have hl : l + 1 ≤ n / 2 := by omega
          rw [ite_eq_left he, ite_eq_left he', ite_eq_left he, hd, Mbox_succ l (n / 2), ite_eq_left hl]
          push_cast
          ring
        · have he' : ¬ (n - 2 * (l + 1)) % 2 = 0 := by omega
          rw [ite_eq_right he, ite_eq_right he', ite_eq_right he]
          ring
      · rw [ite_eq_right hn]
        by_cases he : n % 2 = 0
        · have hl : ¬ l + 1 ≤ n / 2 := by omega
          rw [ite_eq_left he, ite_eq_left he, Mbox_succ l (n / 2), ite_eq_right hl]
          simp
        · rw [ite_eq_right he, ite_eq_right he]
          ring

/-- `S_{u,e}` counts the partitions into even parts `≥ 2u` with length `≡ e (mod 2)`. -/
theorem sArr_eq (u e r : Nat) (hu : 1 ≤ u) : (Ecnt u e r : Int) = Spec.sArr u e r := by
  rw [Ecnt_split]
  unfold Spec.sArr
  rw [← sum_range_eq_list_sum]
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [Ncnt_eq u ℓ r hu]
  simp only [Nat.mul_assoc]
  by_cases h1 : ℓ % 2 = e
  · rw [ite_eq_left h1]
    by_cases h2 : 2 * (u * ℓ) ≤ r
    · rw [ite_eq_left (show ℓ % 2 = e ∧ 2 * (u * ℓ) ≤ r from ⟨h1, h2⟩), invArr_eq]
      by_cases h3 : r % 2 = 0
      · rw [ite_eq_left (show 2 * (u * ℓ) ≤ r ∧ r % 2 = 0 from ⟨h2, h3⟩),
          ite_eq_left (show (r - 2 * (u * ℓ)) % 2 = 0 by omega)]
      · rw [ite_eq_right (show ¬ (2 * (u * ℓ) ≤ r ∧ r % 2 = 0) from fun h => h3 h.2),
          ite_eq_right (show ¬ (r - 2 * (u * ℓ)) % 2 = 0 by omega)]
    · rw [ite_eq_right (show ¬ (2 * (u * ℓ) ≤ r ∧ r % 2 = 0) from fun h => h2 h.1),
        ite_eq_right (show ¬ (ℓ % 2 = e ∧ 2 * (u * ℓ) ≤ r) from fun h => h2 h.2)]
  · rw [ite_eq_right h1, ite_eq_right (show ¬ (ℓ % 2 = e ∧ 2 * (u * ℓ) ≤ r) from fun h => h1 h.1)]

/-- The column `j` of `R_ε(c)`: `Σ_m W_j(m) E_j(c + 1 − j − m)`. -/
def Rcol (ε c j : Nat) : Int :=
  ((List.range (c + 2 - j)).map (fun m =>
    (((Spec.allParts m).filter
      (fun w => w.all (fun x => x % 2 == 1 && decide (x < j)))).length : Int) *
    (((Spec.allParts (c + 1 - j - m)).filter (fun e =>
      e.all (fun x => x % 2 == 0 && decide (j ≤ x + 1)) &&
        (e.length + ε + j) % 2 == 0)).length : Int))).sum

theorem Rrow_cast (ε c : Nat) :
    (Spec.Rrow ε c : Int) = ((List.range' 2 c).map (Rcol ε c)).sum := by
  unfold Spec.Rrow Rcol
  rw [cast_sum_map]
  congr 1
  apply List.map_congr_left
  intro j _
  rw [cast_sum_map]
  congr 1

theorem Rcol_even (ε c u : Nat) (hε : ε ≤ 1) (hu : 1 ≤ u) (hc : 2 * u - 1 ≤ c) :
    Rcol ε c (2 * u) = Spec.conv (Spec.wArr u) (Spec.sArr u ε) (c - (2 * u - 1)) := by
  unfold Rcol Spec.conv
  rw [show c - (2 * u - 1) + 1 = c + 2 - 2 * u by omega]
  congr 1
  apply List.map_congr_left
  intro m _
  rw [Wcount_eq u m (2 * u) (Or.inl rfl), Ec_even u ε _ hε, sArr_eq u ε _ hu,
    show c + 1 - 2 * u - m = c - (2 * u - 1) - m by omega]

theorem Rcol_odd (ε c u : Nat) (hε : ε ≤ 1) (hu : 1 ≤ u) (hc : 2 * u ≤ c) :
    Rcol ε c (2 * u + 1) = Spec.conv (Spec.wArr u) (Spec.sArr u (1 - ε)) (c - 2 * u) := by
  unfold Rcol Spec.conv
  rw [show c - 2 * u + 1 = c + 2 - (2 * u + 1) by omega]
  congr 1
  apply List.map_congr_left
  intro m _
  rw [Wcount_eq u m (2 * u + 1) (Or.inr rfl), Ec_odd u ε _ hε, sArr_eq u (1 - ε) _ hu,
    show c + 1 - (2 * u + 1) - m = c - 2 * u - m by omega]

theorem rec_list_sum_range' (s n : Nat) (F : Nat → Int) :
    ((List.range' s n).map F).sum = ∑ i ∈ Finset.range n, F (s + i) := by
  rw [List.range'_eq_map_range, List.map_map, sum_range_eq_list_sum]
  rfl

theorem rec_sum_range_double (h : Nat → Int) : ∀ c,
    ∑ i ∈ Finset.range (2 * c), h i = ∑ i ∈ Finset.range c, (h (2 * i) + h (2 * i + 1))
  | 0 => by simp
  | c + 1 => by
    rw [show 2 * (c + 1) = 2 * c + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, rec_sum_range_double h c]
    ring

/-- Reindexing the columns `j = 2, …, c + 1` by `j = 2u` and `j = 2u + 1`. -/
theorem sum_range'_two (F : Nat → Int) (c : Nat) :
    ((List.range' 2 c).map F).sum = ((List.range' 1 c).map (fun u =>
      (if 2 * u - 1 ≤ c then F (2 * u) else 0) + (if 2 * u ≤ c then F (2 * u + 1) else 0))).sum := by
  rw [rec_list_sum_range', rec_list_sum_range']
  have h1 : ∑ i ∈ Finset.range c, F (2 + i) =
      ∑ i ∈ Finset.range c, (if 2 + i ≤ c + 1 then F (2 + i) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [ite_eq_left (show 2 + i ≤ c + 1 by omega)]
  have h2 : ∑ i ∈ Finset.range (2 * c), (if 2 + i ≤ c + 1 then F (2 + i) else 0) =
      ∑ i ∈ Finset.range c, (if 2 + i ≤ c + 1 then F (2 + i) else 0) := by
    rw [show 2 * c = c + c by ring, Finset.sum_range_add]
    have h0 : ∑ x ∈ Finset.range c, (if 2 + (c + x) ≤ c + 1 then F (2 + (c + x)) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      rw [ite_eq_right (show ¬ 2 + (c + x) ≤ c + 1 by omega)]
    rw [h0, add_zero]
  rw [h1, ← h2, rec_sum_range_double]
  apply Finset.sum_congr rfl
  intro i _
  rw [show 2 + 2 * i = 2 * (1 + i) by ring, show 2 + (2 * i + 1) = 2 * (1 + i) + 1 by ring]
  congr 1
  · by_cases h : 2 * (1 + i) - 1 ≤ c
    · rw [ite_eq_left h, ite_eq_left (show 2 * (1 + i) ≤ c + 1 by omega)]
    · rw [ite_eq_right h, ite_eq_right (show ¬ 2 * (1 + i) ≤ c + 1 by omega)]
  · by_cases h : 2 * (1 + i) ≤ c
    · rw [ite_eq_left h, ite_eq_left (show 2 * (1 + i) + 1 ≤ c + 1 by omega)]
    · rw [ite_eq_right h, ite_eq_right (show ¬ 2 * (1 + i) + 1 ≤ c + 1 by omega)]

theorem rArr_eq_count (ε c : Nat) (hε : ε ≤ 1) : Spec.rArr ε c = (Spec.Rrow ε c : Int) := by
  rw [Rrow_cast, sum_range'_two]
  unfold Spec.rArr
  congr 1
  apply List.map_congr_left
  intro u hu
  rw [List.mem_range'_1] at hu
  by_cases h1 : 2 * u - 1 ≤ c
  · by_cases h2 : 2 * u ≤ c
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h2, ite_eq_left h2, Rcol_even ε c u hε (by omega) h1,
        Rcol_odd ε c u hε (by omega) h2]
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, ite_eq_right h2, Rcol_even ε c u hε (by omega) h1]
  · have h2 : ¬ 2 * u ≤ c := by omega
    rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2]

/-! ## `img01_eval` and the endpoint check -/

theorem img01_eq_b (H c : Nat) (hH : max c 1 ≤ H) :
    Spec.img01 H c = (Spec.b H (H + c) : Int) := by
  have hc : c ≤ H := (Nat.max_le.mp hH).1
  have h1 : 1 ≤ H := (Nat.max_le.mp hH).2
  rw [Spec.compB c H hc h1]
  unfold Spec.img01
  rw [cArr_eq_count, rArr_eq_count (H % 2) c (by omega)]
  by_cases hce : c % 2 = 0
  · rw [ite_eq_left hce, ite_eq_left hce, pArr_eq_pcount (c / 2) (c / 2) le_rfl, lArr_eq_count,
      oArr_eq_count]
    by_cases hHe : H % 2 = 0
    · rw [ite_eq_left hHe, Spec.Plin_even H c hHe]
      obtain ⟨h, rfl⟩ : ∃ h, H = 2 * h := ⟨H / 2, by omega⟩
      rw [show 2 * h / 2 = h by omega]
      have key : ((2 * h : Nat) : Int) * (Spec.pcount (c / 2) : Int) -
          3 * (Spec.Tcount (c / 2) : Int) +
          ((Spec.Tcount (c / 2) : Int) - 2 * (Spec.Fcount (c / 2) : Int)) =
          2 * ((Spec.pcount (c / 2) : Int) * (h : Int) - (Spec.Tcount (c / 2) : Int) -
            (Spec.Fcount (c / 2) : Int)) := by
        push_cast
        ring
      rw [key, Int.mul_ediv_cancel_left (a := 2) _ (by decide)]
      ring
    · rw [ite_eq_right hHe, Spec.Plin_odd H c (by omega)]
      obtain ⟨h, rfl⟩ : ∃ h, H = 2 * h + 1 := ⟨H / 2, by omega⟩
      rw [show (2 * h + 1 + 1) / 2 = h + 1 by omega]
      have key : (((2 * h + 1 : Nat) : Int) + 1) * (Spec.pcount (c / 2) : Int) -
          3 * (Spec.Tcount (c / 2) : Int) -
          ((Spec.Tcount (c / 2) : Int) - 2 * (Spec.Fcount (c / 2) : Int)) =
          2 * ((Spec.pcount (c / 2) : Int) * ((h + 1 : Nat) : Int) -
            2 * (Spec.Tcount (c / 2) : Int) + (Spec.Fcount (c / 2) : Int)) := by
        push_cast
        ring
      rw [key, Int.mul_ediv_cancel_left (a := 2) _ (by decide)]
      ring
  · rw [ite_eq_right hce, ite_eq_right hce]
    ring

theorem rec_max_le {c H : Nat} (h1 : c ≤ H) (h2 : 1 ≤ H) : max c 1 ≤ H :=
  Nat.max_le.mpr ⟨h1, h2⟩

theorem endpointCheck_iff_at (c : Nat) :
    Spec.endpointCheck c = true ↔ Spec.CompDEndpointAt c := by
  unfold Spec.endpointCheck Spec.CompDEndpointAt
  by_cases h19 : c ≤ 19
  · rw [ite_eq_left h19, ite_eq_left h19]
    by_cases ho : c % 2 = 1
    · rw [ite_eq_left ho, ite_eq_left ho, img01_eq_b 20 c (rec_max_le (by omega) (by omega)),
        img01_eq_b 21 (c - 1) (rec_max_le (by omega) (by omega)),
        show 21 + (c - 1) = 20 + c by omega, decide_eq_true_iff]
      exact Int.ofNat_lt
    · rw [ite_eq_right ho, ite_eq_right ho]
      by_cases h2 : 2 ≤ c
      · rw [ite_eq_left h2, ite_eq_left h2, img01_eq_b (c + 1) (c - 1) (rec_max_le (by omega) (by omega)),
          img01_eq_b c c (rec_max_le (by omega) (by omega)),
          show c + 1 + (c - 1) = c + c by omega, decide_eq_true_iff]
        exact Int.ofNat_le
      · rw [ite_eq_right h2, ite_eq_right h2]
        simp
  · rw [ite_eq_right h19, ite_eq_right h19]
    by_cases h663 : c ≤ 663
    · rw [ite_eq_left h663, ite_eq_left h663]
      by_cases ho : c % 2 = 1
      · rw [ite_eq_left ho, ite_eq_left ho, img01_eq_b (c + 1) c (rec_max_le (by omega) (by omega)),
          img01_eq_b (c + 2) (c - 1) (rec_max_le (by omega) (by omega)),
          show c + 2 + (c - 1) = c + 1 + c by omega, decide_eq_true_iff]
        exact Int.ofNat_lt
      · rw [ite_eq_right ho, ite_eq_right ho, img01_eq_b (c + 1) (c - 1) (rec_max_le (by omega) (by omega)),
          img01_eq_b c c (rec_max_le (by omega) (by omega)),
          show c + 1 + (c - 1) = c + c by omega, decide_eq_true_iff]
        exact Int.ofNat_le
    · rw [ite_eq_right h663, ite_eq_right h663]
      simp

set_option maxRecDepth 100000 in
/-- The twenty endpoint checks for `c ≤ 19`, including the trivial case `c = 0`, by kernel
evaluation of the recurrences. -/
theorem endpointCheck_le19 (c : Nat) (hc : c ≤ 19) : Spec.endpointCheck c = true := by
  interval_cases c <;> decide +kernel

theorem endpoint_le19 (c : Nat) (hc : c ≤ 19) : Spec.CompDEndpointAt c :=
  (endpointCheck_iff_at c).mp (endpointCheck_le19 c hc)

end OddPartHooksQuZangConjectureFails.CompDRec
