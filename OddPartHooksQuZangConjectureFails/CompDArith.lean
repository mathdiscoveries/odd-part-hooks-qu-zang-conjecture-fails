/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.CompBDefs
public import OddPartHooksQuZangConjectureFails.Series
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# Arithmetic core of the near-band parity law (Companion D)

Elementary partition-function arithmetic behind the effective cutoff `c ≥ 664` of the
near-band parity law:

- divisor bounds: `8 τ(j) ≤ σ(j)` for `j ≥ 64`, and the head sum
  `Σ_{j ≤ 63} (8 τ(j) − σ(j))⁺ = 199`;
- `p` is monotone, `T(s) = Σ_{j=1}^{s} τ(j) p(s − j)` and `s p(s) = Σ_{j=1}^{s} σ(j) p(s − j)`;
- the cutoff `8 T(s) ≤ (s + 199) p(s)`, hence `5 T(s) < s p(s)` for `s ≥ 332`;
- the first-column bound `C(2s + 1) ≤ p(s) + 2 T(s)`.

Partitions of `s` are transported from the weakly decreasing lists of `allParts s` to
multisets, where removing or adding `m` copies of a part is a plain multiset operation.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.CompDArith

open OddPartHooksQuZangConjectureFails
open Finset

/-- Number of divisors `τ(j)`. -/
def tauL (j : Nat) : Nat := ((List.range' 1 j).filter (fun d => j % d == 0)).length
/-- Sum of divisors `σ(j)`. -/
def sigmaL (j : Nat) : Nat := ((List.range' 1 j).filter (fun d => j % d == 0)).sum

/-! ## Stage 1: divisor bounds -/

lemma divFilter_toFinset (j : Nat) :
    ((List.range' 1 j).filter (fun d => j % d == 0)).toFinset = Nat.divisors j := by
  ext d
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1, Nat.mem_divisors,
    beq_iff_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨Nat.dvd_of_mod_eq_zero h3, by omega⟩
  · rintro ⟨hd, hj⟩
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hj) hd
    have hpos := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hj)
    exact ⟨⟨hpos, by omega⟩, Nat.mod_eq_zero_of_dvd hd⟩

lemma nodup_divFilter (j : Nat) :
    ((List.range' 1 j).filter (fun d => j % d == 0)).Nodup :=
  List.Nodup.filter _ List.nodup_range'

lemma tauL_eq (j : Nat) : tauL j = (Nat.divisors j).card := by
  rw [← divFilter_toFinset, List.toFinset_card_of_nodup (nodup_divFilter j)]
  rfl

lemma sigmaL_eq (j : Nat) : sigmaL j = ∑ d ∈ Nat.divisors j, d := by
  rw [← divFilter_toFinset, List.sum_toFinset _ (nodup_divFilter j), List.map_id']
  rfl

/-- Complementary divisors of `j ≥ 64` sum to at least `16`. -/
lemma sixteen_le_add {d e : Nat} (h : 64 ≤ d * e) : 16 ≤ d + e := by
  by_contra hc
  have h15 : (d + e) * (d + e) ≤ 15 * 15 := Nat.mul_le_mul (by omega) (by omega)
  zify at h h15
  nlinarith [sq_nonneg ((d : ℤ) - e)]

theorem tau_sigma_tail (j : Nat) (hj : 64 ≤ j) : 8 * tauL j ≤ sigmaL j := by
  rw [tauL_eq, sigmaL_eq]
  have h2 : ∑ d ∈ j.divisors, (d + j / d) = 2 * ∑ d ∈ j.divisors, d := by
    rw [Finset.sum_add_distrib, Nat.sum_div_divisors j (fun d => d)]
    ring
  have h16 : ∑ _d ∈ j.divisors, 16 ≤ ∑ d ∈ j.divisors, (d + j / d) := by
    apply Finset.sum_le_sum
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨e, he⟩ := hd.1
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · subst h0; simp at he; omega
      · exact h0
    rw [he, Nat.mul_div_cancel_left e hd0]
    exact sixteen_le_add (he ▸ hj)
  simp only [Finset.sum_const] at h16
  have : j.divisors.card • 16 = j.divisors.card * 16 := rfl
  omega

theorem tau_sigma_head :
    ((List.range' 1 63).map (fun j => 8 * tauL j - sigmaL j)).sum = 199 := by
  decide +kernel

/-! ## Stage 2: from lists to multisets -/

lemma partsGen_eq : partsGen = Series.partsList (fun _ => true) := by
  funext f n m
  induction f generalizing n m with
  | zero => cases n <;> rfl
  | succ f ih =>
    cases n with
    | zero => rfl
    | succ n => simp only [partsGen, Series.partsList, ih, List.filter_true]

lemma mem_allParts {s : Nat} {l : List Nat} :
    l ∈ allParts s ↔ l.Pairwise (· ≥ ·) ∧ (∀ a ∈ l, 1 ≤ a) ∧ l.sum = s := by
  unfold allParts
  rw [partsGen_eq, Series.mem_partsList_top]
  simp

lemma nodup_allParts (s : Nat) : (allParts s).Nodup := by
  unfold allParts
  rw [partsGen_eq]
  exact Series.nodup_partsList _ _ _ _

lemma eq_of_coe_eq {l₁ l₂ : List Nat} (h₁ : l₁.Pairwise (· ≥ ·)) (h₂ : l₂.Pairwise (· ≥ ·))
    (h : (l₁ : Multiset Nat) = l₂) : l₁ = l₂ :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => Nat.le_antisymm hba hab) h₁ h₂
    (Multiset.coe_eq_coe.mp h)

lemma coe_injOn (s : Nat) : ∀ x ∈ allParts s, ∀ y ∈ allParts s,
    (x : Multiset Nat) = y → x = y := fun _ hx _ hy h =>
  eq_of_coe_eq (mem_allParts.mp hx).1 (mem_allParts.mp hy).1 h

lemma nodup_map_coe (s : Nat) : ((allParts s).map Multiset.ofList).Nodup :=
  List.Nodup.map_on (coe_injOn s) (nodup_allParts s)

/-- The partitions of `s` as multisets of positive parts. -/
def PS (s : Nat) : Finset (Multiset Nat) :=
  ((allParts s).map Multiset.ofList).toFinset

lemma mem_PS {s : Nat} {M : Multiset Nat} :
    M ∈ PS s ↔ (∀ a ∈ M, 1 ≤ a) ∧ M.sum = s := by
  unfold PS
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨_, hpos, hsum⟩ := mem_allParts.mp hl
    exact ⟨fun a ha => hpos a (Multiset.mem_coe.mp ha), by simpa using hsum⟩
  · rintro ⟨hpos, hsum⟩
    refine ⟨M.sort (· ≥ ·), mem_allParts.mpr ⟨Multiset.pairwise_sort _ _, ?_, ?_⟩,
      Multiset.sort_eq _ _⟩
    · intro a ha
      exact hpos a (by rw [← Multiset.sort_eq M (· ≥ ·)]; exact Multiset.mem_coe.mpr ha)
    · rw [← Multiset.sum_coe, Multiset.sort_eq]
      exact hsum

lemma card_PS (s : Nat) : (PS s).card = pcount s := by
  unfold PS pcount
  rw [List.toFinset_card_of_nodup (nodup_map_coe s), List.length_map]

lemma sum_PS (s : Nat) (g : Multiset Nat → Nat) :
    ∑ M ∈ PS s, g M = ((allParts s).map (fun l => g (Multiset.ofList l))).sum := by
  unfold PS
  rw [List.sum_toFinset _ (nodup_map_coe s), List.map_map]
  rfl

lemma Tcount_eq_sum_card (s : Nat) : Tcount s = ∑ M ∈ PS s, Multiset.card M := by
  rw [sum_PS]
  rfl

lemma le_sum_of_mem' {M : Multiset Nat} {a : Nat} (h : a ∈ M) : a ≤ M.sum := by
  induction M using Quot.inductionOn with
  | h l => exact Core.sum_ge_mem (Multiset.mem_coe.mp h)

lemma pcount_pos (s : Nat) : 0 < pcount s := by
  rw [← card_PS]
  apply Finset.card_pos.mpr
  refine ⟨Multiset.replicate s 1, mem_PS.mpr ⟨fun a ha => ?_, by simp⟩⟩
  rw [Multiset.eq_of_mem_replicate ha]

theorem pcount_mono {s t : Nat} (h : s ≤ t) : pcount s ≤ pcount t := by
  rw [← card_PS, ← card_PS]
  apply Finset.card_le_card_of_injOn (fun M => M + Multiset.replicate (t - s) 1)
  · intro M hM
    obtain ⟨hpos, hsum⟩ := mem_PS.mp (Finset.mem_coe.mp hM)
    refine Finset.mem_coe.mpr (mem_PS.mpr ⟨fun a ha => ?_, ?_⟩)
    · rcases Multiset.mem_add.mp ha with ha | ha
      · exact hpos a ha
      · rw [Multiset.eq_of_mem_replicate ha]
    · simp only [Multiset.sum_add, Multiset.sum_replicate, hsum, smul_eq_mul]
      omega
  · intro M _ N _ hMN
    exact add_right_cancel hMN

/-! ## Stage 2: counting multiplicities -/

/-- Removing `m` copies of the part `a`: `#{ν ⊢ s : m ≤ mult_a ν} = p(s − m a)`. -/
lemma card_filter_rep (s a m : Nat) (ha : 1 ≤ a) (hle : m * a ≤ s) :
    ((PS s).filter (fun M => Multiset.replicate m a ≤ M)).card = (PS (s - m * a)).card := by
  apply Finset.card_nbij' (fun M => M - Multiset.replicate m a)
    (fun N => N + Multiset.replicate m a)
  · intro M hM
    dsimp only
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hM
    obtain ⟨hM, hR⟩ := hM
    obtain ⟨hpos, hsum⟩ := mem_PS.mp hM
    have hsplit := congrArg Multiset.sum (Multiset.sub_add_cancel hR)
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hsplit
    refine Finset.mem_coe.mpr (mem_PS.mpr ⟨fun x hx => hpos x
      (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx), by omega⟩)
  · intro N hN
    dsimp only
    obtain ⟨hpos, hsum⟩ := mem_PS.mp (Finset.mem_coe.mp hN)
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    refine ⟨mem_PS.mpr ⟨fun x hx => ?_, ?_⟩, Multiset.le_add_left _ _⟩
    · rcases Multiset.mem_add.mp hx with hx | hx
      · exact hpos x hx
      · rw [Multiset.eq_of_mem_replicate hx]
        exact ha
    · simp only [Multiset.sum_add, Multiset.sum_replicate, hsum, smul_eq_mul]
      omega
  · intro M hM
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hM
    exact Multiset.sub_add_cancel hM.2
  · intro N _
    exact Multiset.add_sub_cancel_right

lemma filter_rep_empty (s a m : Nat) (hgt : s < m * a) :
    ((PS s).filter (fun M => Multiset.replicate m a ≤ M)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro M hM hR
  obtain ⟨_, hsum⟩ := mem_PS.mp hM
  have hsplit := congrArg Multiset.sum (Multiset.sub_add_cancel hR)
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hsplit
  omega

lemma mem_le_of_mem_PS {s : Nat} {M : Multiset Nat} (hM : M ∈ PS s) {a : Nat} (ha : a ∈ M) :
    a ∈ Finset.Icc 1 s := by
  obtain ⟨hpos, hsum⟩ := mem_PS.mp hM
  exact Finset.mem_Icc.mpr ⟨hpos a ha, hsum ▸ le_sum_of_mem' ha⟩

lemma count_le_of_mem_PS {s : Nat} {M : Multiset Nat} (hM : M ∈ PS s) {a : Nat} (ha : 1 ≤ a) :
    M.count a ≤ s := by
  obtain ⟨_, hsum⟩ := mem_PS.mp hM
  have hR : Multiset.replicate (M.count a) a ≤ M := Multiset.le_count_iff_replicate_le.mp le_rfl
  have hsplit := congrArg Multiset.sum (Multiset.sub_add_cancel hR)
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hsplit
  have : M.count a ≤ M.count a * a := Nat.le_mul_of_pos_right _ ha
  omega

/-- `(M.map w).sum` as a sum over part sizes and multiplicity levels. -/
lemma sum_map_eq_levels (s : Nat) (w : Nat → Nat) {M : Multiset Nat} (hM : M ∈ PS s) :
    (M.map w).sum = ∑ a ∈ Finset.Icc 1 s, ∑ m ∈ Finset.Icc 1 s,
      if Multiset.replicate m a ≤ M then w a else 0 := by
  rw [Finset.sum_multiset_map_count]
  rw [Finset.sum_subset (s₁ := M.toFinset) (s₂ := Finset.Icc 1 s)
    (fun a ha => mem_le_of_mem_PS hM (Multiset.mem_toFinset.mp ha))
    (fun a _ ha => by rw [Multiset.count_eq_zero.mpr (by simpa using ha)]; simp)]
  apply Finset.sum_congr rfl
  intro a ha
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have hc := count_le_of_mem_PS hM ha1
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  congr 1
  have : (Finset.Icc 1 s).filter (fun m => Multiset.replicate m a ≤ M) =
      Finset.Icc 1 (M.count a) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, ← Multiset.le_count_iff_replicate_le]
    omega
  rw [this, Nat.card_Icc]
  omega

/-- The weighted multiplicity identity
`Σ_{ν ⊢ s} Σ_{parts x} w(x) = Σ_{a, m ≥ 1, m a ≤ s} w(a) p(s − m a)`. -/
lemma sum_weight_eq (s : Nat) (w : Nat → Nat) :
    ∑ M ∈ PS s, (M.map w).sum = ∑ a ∈ Finset.Icc 1 s, ∑ m ∈ Finset.Icc 1 s,
      if m * a ≤ s then w a * pcount (s - m * a) else 0 := by
  rw [Finset.sum_congr rfl (fun M hM => sum_map_eq_levels s w hM), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  split_ifs with h
  · rw [card_filter_rep s a m (Finset.mem_Icc.mp ha).1 h, card_PS,
      Nat.mul_comm]
  · rw [filter_rep_empty s a m (by omega), Nat.zero_mul]

/-- Regrouping the pairs `(a, m)` by `j = m a`. -/
lemma regroup (s : Nat) (g : Nat → Nat → Nat) :
    (∑ a ∈ Finset.Icc 1 s, ∑ m ∈ Finset.Icc 1 s, if m * a ≤ s then g a (m * a) else 0) =
      ∑ j ∈ Finset.Icc 1 s, ∑ d ∈ Nat.divisors j, g d j := by
  rw [← Finset.sum_product' (f := fun a m => if m * a ≤ s then g a (m * a) else 0),
    ← Finset.sum_filter]
  have key : ∑ p ∈ (Finset.Icc 1 s ×ˢ Finset.Icc 1 s).filter (fun p => p.2 ∣ p.1),
      g p.2 p.1 = ∑ j ∈ Finset.Icc 1 s, ∑ d ∈ Nat.divisors j, g d j :=
    Finset.sum_finset_product _ (Finset.Icc 1 s) (fun j => Nat.divisors j)
      (f := fun p => g p.2 p.1) ?_
  rw [← key]
  · apply Finset.sum_nbij' (fun p => (p.2 * p.1, p.1)) (fun q => (q.2, q.1 / q.2))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      refine ⟨⟨⟨?_, hp.2⟩, ?_⟩, Dvd.intro_left _ rfl⟩
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      · omega
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨e, he⟩⟩ := hq
      have hq2 : 0 < q.2 := by omega
      rw [he, Nat.mul_div_cancel_left e hq2]
      have he1 : 1 ≤ e := by
        rcases Nat.eq_zero_or_pos e with h0 | h0
        · subst h0; simp at he; omega
        · exact h0
      refine ⟨⟨⟨by omega, by omega⟩, he1, ?_⟩, ?_⟩
      · have : e ≤ q.2 * e := Nat.le_mul_of_pos_left e hq2
        omega
      · rw [Nat.mul_comm]; omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      ext
      · rfl
      · exact Nat.mul_div_cancel _ (by omega)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
      ext
      · exact Nat.div_mul_cancel hq.2
      · rfl
    · intro p _
      rfl
  · intro p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, _⟩, hd⟩
      exact ⟨⟨h1, h2⟩, hd, by omega⟩
    · rintro ⟨⟨h1, h2⟩, hd, h0⟩
      have hle := Nat.le_of_dvd (by omega) hd
      have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
      exact ⟨⟨⟨h1, h2⟩, hpos, by omega⟩, hd⟩

lemma sum_range'_eq (s : Nat) (f : Nat → Nat) :
    ((List.range' 1 s).map f).sum = ∑ j ∈ Finset.Icc 1 s, f j := by
  have : (List.range' 1 s).toFinset = Finset.Icc 1 s := by
    ext j
    simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]
    omega
  rw [← this, List.sum_toFinset _ List.nodup_range']

/-- `T(s)` as the double sum `Σ_{a, m ≥ 1, m a ≤ s} p(s − m a)`. -/
lemma Tcount_eq_double (s : Nat) : Tcount s = ∑ a ∈ Finset.Icc 1 s, ∑ m ∈ Finset.Icc 1 s,
    if m * a ≤ s then pcount (s - m * a) else 0 := by
  rw [Tcount_eq_sum_card]
  have := sum_weight_eq s (fun _ => 1)
  simp only [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, Nat.mul_one,
    Nat.one_mul] at this
  exact this

theorem Tcount_eq_sum_tau (s : Nat) :
    Tcount s = ((List.range' 1 s).map (fun j => tauL j * pcount (s - j))).sum := by
  rw [Tcount_eq_double, sum_range'_eq,
    regroup s (fun _ j => pcount (s - j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_const, smul_eq_mul, tauL_eq]

theorem mul_pcount_eq_sum_sigma (s : Nat) :
    s * pcount s = ((List.range' 1 s).map (fun j => sigmaL j * pcount (s - j))).sum := by
  have h1 : s * pcount s = ∑ M ∈ PS s, (M.map (fun x => x)).sum := by
    rw [← card_PS, Finset.card_eq_sum_ones, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro M hM
    rw [Multiset.map_id', (mem_PS.mp hM).2, Nat.mul_one]
  rw [h1, sum_weight_eq, sum_range'_eq, regroup s (fun d j => d * pcount (s - j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [sigmaL_eq, Finset.sum_mul]

/-! ## Stage 3: the effective cutoff -/

lemma head_sum_le (s : Nat) :
    ∑ j ∈ Finset.Icc 1 s, (8 * tauL j - sigmaL j) ≤ 199 := by
  rw [← Finset.sum_filter_of_ne (p := fun j => j ≤ 63)]
  · calc ∑ j ∈ (Finset.Icc 1 s).filter (fun j => j ≤ 63), (8 * tauL j - sigmaL j)
        ≤ ∑ j ∈ Finset.Icc 1 63, (8 * tauL j - sigmaL j) := by
          apply Finset.sum_le_sum_of_subset
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
          omega
      _ = 199 := by rw [← sum_range'_eq, tau_sigma_head]
  · intro j _ hj
    by_contra h
    have := tau_sigma_tail j (by omega)
    omega

theorem eight_T_le (s : Nat) : 8 * Tcount s ≤ (s + 199) * pcount s := by
  rw [Tcount_eq_sum_tau, sum_range'_eq, Nat.add_mul, mul_pcount_eq_sum_sigma, sum_range'_eq,
    Finset.mul_sum]
  have hpt : ∀ j ∈ Finset.Icc 1 s, 8 * (tauL j * pcount (s - j)) ≤
      sigmaL j * pcount (s - j) + (8 * tauL j - sigmaL j) * pcount s := by
    intro j _
    have hp := pcount_mono (Nat.sub_le s j)
    have h8 : 8 * tauL j ≤ sigmaL j + (8 * tauL j - sigmaL j) := by omega
    calc 8 * (tauL j * pcount (s - j)) = (8 * tauL j) * pcount (s - j) := by ring
      _ ≤ (sigmaL j + (8 * tauL j - sigmaL j)) * pcount (s - j) := Nat.mul_le_mul_right _ h8
      _ = sigmaL j * pcount (s - j) + (8 * tauL j - sigmaL j) * pcount (s - j) := by ring
      _ ≤ sigmaL j * pcount (s - j) + (8 * tauL j - sigmaL j) * pcount s :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hp) _
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (head_sum_le s)) _

theorem five_T_lt (s : Nat) (hs : 332 ≤ s) : 5 * Tcount s < s * pcount s := by
  have h8 := eight_T_le s
  have hp := pcount_pos s
  nlinarith

/-! ## Stage 4: the first-column bound -/

lemma sum_Icc_one (n : Nat) (f : Nat → Nat) :
    ∑ i ∈ Finset.Icc 1 n, f i = ∑ i ∈ Finset.range n, f (i + 1) := by
  apply Finset.sum_nbij' (· - 1) (· + 1)
  · intro i hi
    simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
    omega
  · intro i hi
    simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    omega
  · intro i _
    simp
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    congr 1
    omega

/-- `T(s)` as a double sum over `a, b < s` with part `a + 1` repeated at least `b + 1` times. -/
lemma Tcount_eq_range (s : Nat) : Tcount s = ∑ a ∈ Finset.range s, ∑ b ∈ Finset.range s,
    if (b + 1) * (a + 1) ≤ s then pcount (s - (b + 1) * (a + 1)) else 0 := by
  rw [Tcount_eq_double, sum_Icc_one]
  apply Finset.sum_congr rfl
  intro a _
  rw [sum_Icc_one]

/-- The bounding sum `Σ_{a, b ≥ 0, a + (2a + 1) b ≤ s} p(s − a − (2a + 1) b)`. -/
def CB (s : Nat) : Nat := ∑ a ∈ Finset.range (s + 1), ∑ b ∈ Finset.range (s + 1),
  if a + (2 * a + 1) * b ≤ s then pcount (s - a - (2 * a + 1) * b) else 0

lemma CB_row_succ_le (s a : Nat) :
    (∑ b ∈ Finset.range (s + 1), if (a + 1) + (2 * (a + 1) + 1) * b ≤ s then
        pcount (s - (a + 1) - (2 * (a + 1) + 1) * b) else 0) ≤
      ∑ b ∈ Finset.range s,
        if (b + 1) * (a + 1) ≤ s then pcount (s - (b + 1) * (a + 1)) else 0 := by
  have hterm : ∀ b ∈ Finset.range (s + 1),
      (if (a + 1) + (2 * (a + 1) + 1) * b ≤ s then
        pcount (s - (a + 1) - (2 * (a + 1) + 1) * b) else 0) ≤
      (if (b + 1) * (a + 1) ≤ s then pcount (s - (b + 1) * (a + 1)) else 0) := by
    intro b _
    have hk : (b + 1) * (a + 1) ≤ (a + 1) + (2 * (a + 1) + 1) * b := by nlinarith
    split_ifs with h1 h2 h2
    · exact pcount_mono (by omega)
    · omega
    · exact Nat.zero_le _
    · exact le_rfl
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_range_succ]
  have hlast : ¬ (s + 1) * (a + 1) ≤ s := by nlinarith
  simp [hlast]

lemma CB_row_zero_le (s : Nat) :
    (∑ b ∈ Finset.range (s + 1), if 0 + (2 * 0 + 1) * b ≤ s then
        pcount (s - 0 - (2 * 0 + 1) * b) else 0) ≤ pcount s + Tcount s := by
  rw [Finset.sum_range_succ']
  simp only [Nat.mul_zero, Nat.zero_add, Nat.one_mul, Nat.sub_zero, Nat.zero_le, ite_true]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · have hrow : (∑ b ∈ Finset.range s, if b + 1 ≤ s then pcount (s - (b + 1)) else 0) ≤
        Tcount s := by
      rw [Tcount_eq_range]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun a => ∑ b ∈ Finset.range s,
          if (b + 1) * (a + 1) ≤ s then pcount (s - (b + 1) * (a + 1)) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
      simp only [Nat.zero_add, Nat.mul_one]
    omega

lemma CB_le (s : Nat) : CB s ≤ pcount s + 2 * Tcount s := by
  unfold CB
  rw [Finset.sum_range_succ']
  have h1 := Finset.sum_le_sum (fun a (_ : a ∈ Finset.range s) => CB_row_succ_le s a)
  rw [← Tcount_eq_range] at h1
  have h0 := CB_row_zero_le s
  omega

/-- A partition of `2s + 1` with a single odd part size is `(2a + 1)^{2b + 1}` plus a doubled
partition of `s − a − (2a + 1) b`. -/
lemma oneOdd_decomp {s : Nat} {l : List Nat} (hl : l ∈ allParts (2 * s + 1))
    (h : oneOddSize l = true) :
    ∃ a b : Nat, a + (2 * a + 1) * b ≤ s ∧ ∃ N ∈ PS (s - a - (2 * a + 1) * b),
      (l : Multiset Nat) = Multiset.replicate (2 * b + 1) (2 * a + 1) + N.map (2 * ·) := by
  obtain ⟨_, hpos, hsum⟩ := mem_allParts.mp hl
  have hperm := List.filter_append_perm (fun x => x % 2 == 1) l
  cases hO : l.filter (fun x => x % 2 == 1) with
  | nil => simp [oneOddSize, hO] at h
  | cons o t =>
    simp only [oneOddSize, hO, List.all_eq_true, beq_iff_eq] at h
    rw [hO] at hperm
    have ho : o % 2 = 1 := by
      have hmem : o ∈ l.filter (fun x => x % 2 == 1) := by rw [hO]; simp
      simpa using (List.mem_filter.mp hmem).2
    have hrep : o :: t = List.replicate (t.length + 1) o := by
      rw [List.eq_replicate_iff]
      refine ⟨by simp, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with hx | hx
      · exact hx
      · exact h x hx
    set E := l.filter (fun x => !(x % 2 == 1)) with hE
    have hEmem : ∀ x ∈ E, x % 2 = 0 ∧ 1 ≤ x := by
      intro x hx
      rw [hE, List.mem_filter] at hx
      refine ⟨?_, hpos x hx.1⟩
      have := hx.2
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at this
      omega
    set N : Multiset Nat := ((E.map (· / 2) : List Nat) : Multiset Nat) with hN
    have hNmap : N.map (2 * ·) = (E : Multiset Nat) := by
      rw [hN, Multiset.map_coe, List.map_map]
      congr 1
      conv_rhs => rw [← List.map_id E]
      apply List.map_congr_left
      intro x hx
      have := (hEmem x hx).1
      simp only [Function.comp_apply, id_eq]
      omega
    have hl_eq : (l : Multiset Nat) =
        Multiset.replicate (t.length + 1) o + (E : Multiset Nat) := by
      rw [← Multiset.coe_replicate, ← hrep, Multiset.coe_add]
      exact (Multiset.coe_eq_coe.mpr hperm).symm
    have hsum2 : (t.length + 1) * o + 2 * N.sum = 2 * s + 1 := by
      have := congrArg Multiset.sum hl_eq
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, ← hNmap,
        Multiset.sum_map_mul_left, Multiset.map_id', Multiset.sum_coe, hsum] at this
      omega
    obtain ⟨a, rfl⟩ : ∃ a, o = 2 * a + 1 := ⟨o / 2, by omega⟩
    have hk : (t.length + 1) % 2 = 1 := by
      by_contra hc
      have hk2 : t.length + 1 = 2 * ((t.length + 1) / 2) := by omega
      rw [hk2] at hsum2
      have : 2 * ((t.length + 1) / 2) * (2 * a + 1) =
          2 * (((t.length + 1) / 2) * (2 * a + 1)) := by ring
      omega
    obtain ⟨b, hb⟩ : ∃ b, t.length + 1 = 2 * b + 1 := ⟨(t.length + 1) / 2, by omega⟩
    rw [hb] at hsum2 hl_eq
    have hexp : (2 * b + 1) * (2 * a + 1) = 2 * (a + (2 * a + 1) * b) + 1 := by ring
    refine ⟨a, b, by omega, N, mem_PS.mpr ⟨fun x hx => ?_, by omega⟩, ?_⟩
    · rw [hN, Multiset.mem_coe, List.mem_map] at hx
      obtain ⟨e, he, rfl⟩ := hx
      have := hEmem e he
      omega
    · rw [hl_eq, hNmap]

lemma Ccount_le_CB (s : Nat) : Ccount (2 * s + 1) ≤ CB s := by
  classical
  let I := ((Finset.range (s + 1)) ×ˢ (Finset.range (s + 1))).filter
    (fun ab : Nat × Nat => ab.1 + (2 * ab.1 + 1) * ab.2 ≤ s)
  let S := I.sigma (fun ab => PS (s - ab.1 - (2 * ab.1 + 1) * ab.2))
  let F : (Σ _ : Nat × Nat, Multiset Nat) → Multiset Nat := fun x =>
    Multiset.replicate (2 * x.1.2 + 1) (2 * x.1.1 + 1) + x.2.map (2 * ·)
  have hcard : S.card = CB s := by
    rw [Finset.card_sigma]
    unfold CB
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    split_ifs <;> simp [card_PS]
  have hnd : (((allParts (2 * s + 1)).filter oneOddSize).map Multiset.ofList).Nodup :=
    List.Nodup.map_on (fun x hx y hy hxy => coe_injOn _ x (List.mem_of_mem_filter hx) y
      (List.mem_of_mem_filter hy) hxy) ((nodup_allParts _).filter _)
  have hlen : Ccount (2 * s + 1) =
      (((allParts (2 * s + 1)).filter oneOddSize).map Multiset.ofList).toFinset.card := by
    unfold Ccount
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  have hsub : (((allParts (2 * s + 1)).filter oneOddSize).map Multiset.ofList).toFinset ⊆
      S.image F := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨l, ⟨hl, hone⟩, rfl⟩ := hx
    obtain ⟨a, b, hab, N, hN, heq⟩ := oneOdd_decomp hl hone
    have hb : b ≤ (2 * a + 1) * b := Nat.le_mul_of_pos_left b (by omega)
    refine Finset.mem_image.mpr ⟨⟨(a, b), N⟩, ?_, heq.symm⟩
    refine Finset.mem_sigma.mpr ⟨?_, hN⟩
    simp only [I, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, hab⟩
  calc Ccount (2 * s + 1) = _ := hlen
    _ ≤ (S.image F).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = CB s := hcard

theorem Ccount_odd_le (s : Nat) : Ccount (2 * s + 1) ≤ pcount s + 2 * Tcount s :=
  (Ccount_le_CB s).trans (CB_le s)

end OddPartHooksQuZangConjectureFails.CompDArith
