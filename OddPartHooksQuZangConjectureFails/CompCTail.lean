/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.SpecDefsTail
public import OddPartHooksQuZangConjectureFails.CompCConv
public import OddPartHooksQuZangConjectureFails.CompC
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The periodic-residue tail of the majorant certificate (`CompCTail`)

Pure-kernel proof of the step from the finite residue checks of the step-`h` majorant
certificate of Theorem `thm:compC-finite` to the universal tail hypothesis `htail` of
`Spec.nonneg_of_bdiff_cert`, for `u ≥ 1`, the certified series `G_u = T_u V_k` with
`T_u = Π_{t < u} (1 − x^{2t+1})^{-1}` and a period `h ≥ 1` divisible by `1, 3, …, 2u − 1`
(the certificate is `u = 5`, `h = 315`):

- backward differences are multiplications by `1 − x^h`, so
  `Δ_h^{u−1} T_u = B_{u,h}/(1 − x^h)` with the polynomial `B_{u,h} = Π_t (1 − x^h)/(1 − x^{2t+1})`;
- `V_k = C + Σ_s ρ_s/(1 − x^s)`, regrouping the terms of the marked-row ratios `R_k`, `R_{k+1}` by
  their denominators `s ∈ {1, 2, 4, …, 2(k + 1)}`, gives
  `Δ_h^{u−1} G_u = C B_{u,h}/(1 − x^h) + Σ_s g_s` (`tail_decomp`);
- `B_{u,h} ρ_s` vanishes from `u h + deg ρ` on, so beyond that point `C B_{u,h}/(1 − x^h)` is
  `h`-periodic and the increment of `g_s` over `p_s h` steps (`p_s = s/gcd(s, h)`) depends only on
  the residue modulo `h`: this is the residue form with periodic parts and slopes
  (`tail_residue`);
- zero slopes and, at every residue, a nonnegative `tailMin` (the scaled `C` term plus the sum over
  `s` of the one-period minima) give
  `Δ_h^{u−1} G_u ≥ 0` on the tail (`htail_of_tail_checks`), then `G_u ≥ 0` everywhere with the
  boundary and prefix checks (`Gser_nonneg_of_tail_checks`), and the majorant through
  `P V_k = (P/T_u) G_u`, where `P/T_u` counts partitions into odd parts at least `2u + 1`
  (`compC_maj_of_tail_checks`).

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace OddPartHooksQuZangConjectureFails.CompCTail

open OddPartHooksQuZangConjectureFails.Series
open OddPartHooksQuZangConjectureFails.CompCConv

/-! ## List-sum and fold helpers -/

theorem list_sum_mul_left (L : List Nat) (c : Int) (f : Nat → Int) :
    c * (L.map f).sum = (L.map (fun s => c * f s)).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [mul_add, ih]

theorem list_sum_add (L : List Nat) (f g : Nat → Int) :
    (L.map (fun s => f s + g s)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

theorem list_sum_sub_mul (L : List Nat) (a b d : Nat → Int) (c : Int) :
    (L.map (fun s => a s - c * (b s - d s))).sum =
      (L.map a).sum - c * ((L.map b).sum - (L.map d).sum) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

theorem list_sum_congr (L : List Nat) (f g : Nat → Int) (h : ∀ s ∈ L, f s = g s) :
    (L.map f).sum = (L.map g).sum := by
  rw [List.map_congr_left h]

theorem list_sum_le (L : List Nat) (f g : Nat → Int) (h : ∀ s ∈ L, f s ≤ g s) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (by simp)) (ih (fun s hs => h s (by simp [hs])))

/-- Every member of a list is at most its right fold by an upper-bound operation. -/
theorem le_foldr_of (m : Nat → Nat → Nat) (hl : ∀ x y, x ≤ m x y) (hr : ∀ x y, y ≤ m x y)
    (init : Nat) : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ l.foldr m init
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hl _ _
    · exact le_trans (le_foldr_of m hl hr init l x hx) (hr _ _)

/-- A left fold by a lower-bound operation is at most its start and every member. -/
theorem foldl_le_of (m : Int → Int → Int) (hl : ∀ x y, m x y ≤ x) (hr : ∀ x y, m x y ≤ y) :
    ∀ (l : List Int) (init : Int), (∀ x ∈ l, l.foldl m init ≤ x) ∧ l.foldl m init ≤ init
  | [], init => by simp
  | y :: l, init => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := foldl_le_of m hl hr l (m init y)
    refine ⟨fun x hx => ?_, le_trans h2 (hl _ _)⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_trans h2 (hr _ _)
    · exact h1 x hx

/-- The one-period minimum is at most every value it ranges over. -/
theorem minUpTo_le (f : Nat → Int) (p j : Nat) (hj : j < p) : Spec.minUpTo f p ≤ f j := by
  unfold Spec.minUpTo
  exact (foldl_le_of _ (fun x y => Int.min_le_left x y) (fun x y => Int.min_le_right x y) _ _).1
    (f j) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

/-! ## Backward differences are multiplications by `1 − x^h` -/

theorem bdiff_eq (h : Nat) (a : Nat → Int) : Spec.bdiff h a = mul1Minus h a := by
  funext n
  unfold Spec.bdiff mul1Minus
  split_ifs <;> simp

theorem bdiffIter_succ (h t : Nat) (a : Nat → Int) :
    Spec.bdiffIter h (t + 1) a = mul1Minus h (Spec.bdiffIter h t a) := by
  show Spec.bdiff h (Spec.bdiffIter h t a) = _
  rw [bdiff_eq]

theorem bdiffIter_mulFPS (h t : Nat) (f g : FPS) :
    Spec.bdiffIter h t (mulFPS f g) = mulFPS (Spec.bdiffIter h t f) g := by
  induction t with
  | zero => rfl
  | succ t ih => rw [bdiffIter_succ, bdiffIter_succ, ih, mul1Minus_mulFPS_left]

theorem bdiffIter_div1Minus (h t s : Nat) (f : FPS) :
    Spec.bdiffIter h t (div1Minus s f) = div1Minus s (Spec.bdiffIter h t f) := by
  unfold div1Minus
  rw [mulFPS_comm, bdiffIter_mulFPS, mulFPS_comm]

/-! ## The polynomial `B_{u,h}` and `Δ_h^{u−1} T_u = B_{u,h}/(1 − x^h)` -/

theorem conv_fun (f g : FPS) : Spec.conv f g = mulFPS f g := funext (conv_eq_mulFPS f g)

theorem mul1Minus_geomFPS_tailGeo (s h : Nat) (hs : 1 ≤ s) (hsh : h % s = 0) :
    mul1Minus h (geomFPS s) = Spec.tailGeo s h := by
  funext n
  unfold mul1Minus geomFPS Spec.tailGeo
  have hsh' : s ∣ h := Nat.dvd_of_mod_eq_zero hsh
  by_cases hn : n < h
  · have hnh : ¬ h ≤ n := by omega
    simp only [hnh, if_false, sub_zero]
    by_cases hd : n % s = 0
    · have hdv : s ∣ n := Nat.dvd_of_mod_eq_zero hd
      simp [hs, hdv, hn, hd]
    · have hdv : ¬ s ∣ n := fun h' => hd (Nat.mod_eq_zero_of_dvd h')
      simp [hdv, hd]
  · have hle : h ≤ n := by omega
    simp only [hle, if_true, hn, false_and, if_false]
    have h1 : s ∣ n → s ∣ n - h := fun hd => Nat.dvd_sub hd hsh'
    have h2 : s ∣ n - h → s ∣ n := fun hd => by
      have := Nat.dvd_add hd hsh'
      rwa [Nat.sub_add_cancel hle] at this
    by_cases hd : s ∣ n
    · simp [hs, hd, h1 hd]
    · have hd' : ¬ s ∣ n - h := fun h' => hd (h2 h')
      simp [hd, hd']

theorem tailPoly_succ (u h : Nat) :
    Spec.tailPoly (u + 1) h = Spec.conv (Spec.tailGeo (2 * u + 1) h) (Spec.tailPoly u h) := by
  unfold Spec.tailPoly
  rw [List.range_succ, List.foldl_append]
  rfl

theorem wArr_succ (u : Nat) : Spec.wArr (u + 1) = div1Minus (2 * u + 1) (Spec.wArr u) :=
  divX_eq_div1Minus (2 * u + 1) (by omega) (Spec.wArr u)

/-- `(1 − x^h)^u T_u = B_{u,h}` when every `2t + 1 < 2u` divides `h`. -/
theorem tailPoly_eq (u h : Nat) (hdiv : ∀ t : Nat, t < u → h % (2 * t + 1) = 0) :
    Spec.tailPoly u h = Spec.bdiffIter h u (Spec.wArr u) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [tailPoly_succ, ih (fun t ht => hdiv t (by omega)), conv_fun,
      ← mul1Minus_geomFPS_tailGeo (2 * u + 1) h (by omega) (hdiv u (by omega)), wArr_succ,
      bdiffIter_div1Minus, bdiffIter_succ]
    unfold div1Minus
    rw [← mul1Minus_mulFPS_right, mul1Minus_mulFPS_left]

/-- `Δ_h^{u−1} T_u = B_{u,h}/(1 − x^h)`. -/
theorem bdiffIter_wArr (u h : Nat) (hu : 1 ≤ u) (hh : 1 ≤ h)
    (hdiv : ∀ t : Nat, t < u → h % (2 * t + 1) = 0) :
    Spec.bdiffIter h (u - 1) (Spec.wArr u) = div1Minus h (Spec.tailPoly u h) := by
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  rw [tailPoly_eq (v + 1) h hdiv, bdiffIter_succ, div1Minus_mul1Minus hh, Nat.add_sub_cancel]

/-! ## Supports -/

theorem conv_support (f g : FPS) (a c n : Nat) (hf : ∀ i, a < i → f i = 0)
    (hg : ∀ j, c < j → g j = 0) (hn : a + c < n) : mulFPS f g n = 0 := by
  unfold mulFPS
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  by_cases hia : a < i
  · rw [hf i hia, zero_mul]
  · rw [hg (n - i) (by omega), mul_zero]

theorem tailGeo_support (s h n : Nat) (hn : h - 1 < n) : Spec.tailGeo s h n = 0 := by
  unfold Spec.tailGeo
  rw [if_neg (by omega)]

/-- `B_{u,h}` has degree at most `u (h − 1)`. -/
theorem tailPoly_support (u h : Nat) : ∀ n, u * (h - 1) < n → Spec.tailPoly u h n = 0 := by
  induction u with
  | zero =>
    intro n hn
    have hn0 : n ≠ 0 := by simp at hn; omega
    show Spec.unitSer n = 0
    simp [Spec.unitSer, hn0]
  | succ u ih =>
    intro n hn
    rw [tailPoly_succ, conv_eq_mulFPS]
    rw [Nat.succ_mul] at hn
    exact conv_support _ _ (h - 1) (u * (h - 1)) n (fun i hi => tailGeo_support _ _ _ hi) ih
      (by omega)

theorem boxCount_support (h d m : Nat) (hm : h * d < m) : Spec.boxCount h d m = 0 := by
  rw [boxCount_eq]
  exact boxFPS_eq_zero_of_gt hm

/-- The numerator `N_{A,r}` vanishes beyond `tailTermDeg H A r`. -/
theorem ratioNum_support (H A r n : Nat) (hn : Spec.tailTermDeg H A r < n) :
    Spec.ratioNum H A r n = 0 := by
  unfold Spec.ratioNum
  unfold Spec.tailTermDeg at hn
  generalize 2 * (A / 2) + r * (r - 1) + (if A % 2 = 0 then 1 else 3) * (H - 1 - A + 1 + r) = off
    at hn ⊢
  by_cases hc : off ≤ n ∧ (n - off) % 2 = 0
  · rw [if_pos hc, conv_eq_mulFPS, conv_support _ _ ((H - 1 - A) * (A / 2)) (r * (A / 2 - r)) _
      (fun i hi => boxCount_support _ _ _ hi) (fun j hj => boxCount_support _ _ _ hj), mul_zero]
    generalize (H - 1 - A) * (A / 2) = X at hn ⊢
    generalize r * (A / 2 - r) = Y at hn ⊢
    omega
  · rw [if_neg hc]

theorem tailTermDeg_le (k e A r : Nat) (he : e < 2) (hA : A < k + e) (hr : r ≤ A / 2) :
    Spec.tailTermDeg (k + e) A r ≤ Spec.tailNumDeg k := by
  unfold Spec.tailNumDeg
  have hl : ∀ x y : Nat, x ≤ max x y := fun x y => Nat.le_max_left x y
  have hr' : ∀ x y : Nat, y ≤ max x y := fun x y => Nat.le_max_right x y
  refine le_trans ?_ (le_foldr_of _ hl hr' 0 _ _ (List.mem_map.mpr ⟨e, List.mem_range.mpr he, rfl⟩))
  refine le_trans ?_ (le_foldr_of _ hl hr' 0 _ _ (List.mem_map.mpr ⟨A, List.mem_range.mpr hA, rfl⟩))
  exact le_foldr_of _ hl hr' 0 _ _ (List.mem_map.mpr ⟨r, List.mem_range.mpr (by omega), rfl⟩)

theorem tailNumAt_support (H s n : Nat)
    (hn : ∀ A, A < H → ∀ r, r ≤ A / 2 → Spec.tailTermDeg H A r < n) :
    Spec.tailNumAt H s n = 0 := by
  unfold Spec.tailNumAt
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
  rw [List.mem_range] at hA hr
  split_ifs
  · exact ratioNum_support H A r n (hn A hA r (by omega))
  · rfl

/-- Every numerator `ρ_s` of `V_k` vanishes beyond `tailNumDeg k`. -/
theorem tailNum_support (k s n : Nat) (hn : Spec.tailNumDeg k < n) : Spec.tailNum k s n = 0 := by
  have h0 : Spec.tailNumAt k s n = 0 := tailNumAt_support k s n (fun A hA r hr => by
    have := tailTermDeg_le k 0 A r (by omega) (by omega) hr
    rw [Nat.add_zero] at this
    omega)
  have h1 : Spec.tailNumAt (k + 1) s n = 0 := tailNumAt_support (k + 1) s n (fun A hA r hr => by
    have := tailTermDeg_le k 1 A r (by omega) hA hr
    omega)
  unfold Spec.tailNum
  rw [h0, h1]
  have hn0 : n ≠ 0 := by omega
  simp [Spec.unitSer, hn0]

/-- `B_{u,h} ρ_s` vanishes from `u h + tailNumDeg k` on. -/
theorem F_support (u h k s : Nat) (hu : 1 ≤ u) (hh : 1 ≤ h) (m : Nat)
    (hm : u * h + Spec.tailNumDeg k ≤ m) :
    mulFPS (Spec.tailPoly u h) (Spec.tailNum k s) m = 0 := by
  apply conv_support _ _ (u * (h - 1)) (Spec.tailNumDeg k) m (tailPoly_support u h)
    (fun j hj => tailNum_support k s j hj)
  have e : u * (h - 1) + u = u * h := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  omega

/-! ## `V_k = C + Σ_s ρ_s/(1 − x^s)` -/

theorem divX_eq_sum (a : Nat) (f : FPS) (n : Nat) :
    Spec.divX a f n = ∑ j ∈ Finset.range (n / a + 1), f (n - j * a) := by
  unfold Spec.divX
  rw [sum_range_eq_list_sum]

theorem divX_finset_sum {ι : Type} (S : Finset ι) (a : Nat) (F : ι → FPS) (n : Nat) :
    Spec.divX a (fun m => ∑ x ∈ S, F x m) n = ∑ x ∈ S, Spec.divX a (F x) n := by
  simp only [divX_eq_sum]
  exact Finset.sum_comm

theorem divX_ite (c : Prop) [Decidable c] (a : Nat) (f : FPS) (n : Nat) :
    Spec.divX a (fun m => if c then f m else 0) n = if c then Spec.divX a f n else 0 := by
  by_cases hc : c
  · simp only [hc, if_true]
  · simp only [hc, if_false, divX_eq_sum, Finset.sum_const_zero]

theorem divX_one_neg_unit (n : Nat) : Spec.divX 1 (fun m => -Spec.unitSer m) n = -1 := by
  rw [divX_eq_sum, Nat.div_one, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp [Spec.unitSer]
  · intro j hj
    rw [Finset.mem_range] at hj
    have hne : n - j ≠ 0 := by omega
    simp [Spec.unitSer, hne]

theorem tailNumAt_eq_sum (H s m : Nat) :
    Spec.tailNumAt H s m = ∑ A ∈ Finset.range H, ∑ r ∈ Finset.range (A / 2 + 1),
      if 2 * (H - 1 - A + 1 + r) = s then Spec.ratioNum H A r m else 0 := by
  unfold Spec.tailNumAt
  simp only [← sum_range_eq_list_sum]

theorem ratio_eq_sum (H n : Nat) :
    Spec.ratio H n = ∑ A ∈ Finset.range H, ∑ r ∈ Finset.range (A / 2 + 1),
      Spec.divX (2 * (H - 1 - A + 1 + r)) (Spec.ratioNum H A r) n := by
  unfold Spec.ratio
  simp only [← sum_range_eq_list_sum]

theorem sum_tailDenoms (k : Nat) (F : Nat → Int) :
    ((Spec.tailDenoms k).map F).sum = F 1 + ∑ t ∈ Finset.range (k + 1), F (2 * (t + 1)) := by
  unfold Spec.tailDenoms
  rw [List.map_cons, List.sum_cons, List.map_map, sum_range_eq_list_sum]
  rfl

theorem tailDenoms_pos (k s : Nat) (hs : s ∈ Spec.tailDenoms k) : 1 ≤ s := by
  unfold Spec.tailDenoms at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact le_refl 1
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
    omega

/-- Regrouping the terms of `R_H` (`H ≤ k + 1`) by their denominators `s ∈ tailDenoms k`. -/
theorem sum_divX_tailNumAt (k H n : Nat) (hH : H ≤ k + 1) :
    ((Spec.tailDenoms k).map (fun s => Spec.divX s (Spec.tailNumAt H s) n)).sum =
      Spec.ratio H n := by
  have hterm : ∀ s, Spec.divX s (Spec.tailNumAt H s) n =
      ∑ A ∈ Finset.range H, ∑ r ∈ Finset.range (A / 2 + 1),
        if 2 * (H - 1 - A + 1 + r) = s then
          Spec.divX (2 * (H - 1 - A + 1 + r)) (Spec.ratioNum H A r) n else 0 := by
    intro s
    have hfun : Spec.tailNumAt H s = fun m => ∑ A ∈ Finset.range H,
        ∑ r ∈ Finset.range (A / 2 + 1),
          if 2 * (H - 1 - A + 1 + r) = s then Spec.ratioNum H A r m else 0 :=
      funext (tailNumAt_eq_sum H s)
    rw [hfun, divX_finset_sum]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [divX_finset_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [divX_ite]
    split_ifs with hc
    · rw [hc]
    · rfl
  rw [sum_tailDenoms]
  simp only [hterm]
  have hzero : ∑ A ∈ Finset.range H, ∑ r ∈ Finset.range (A / 2 + 1),
      (if 2 * (H - 1 - A + 1 + r) = 1 then
        Spec.divX (2 * (H - 1 - A + 1 + r)) (Spec.ratioNum H A r) n else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro A _
    apply Finset.sum_eq_zero
    intro r _
    rw [if_neg (by omega)]
  rw [hzero, zero_add, Finset.sum_comm, ratio_eq_sum]
  refine Finset.sum_congr rfl (fun A hA => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  rw [Finset.mem_range] at hA hr
  rw [Finset.sum_eq_single (H - 1 - A + r)]
  · rw [if_pos (by omega)]
  · intro t _ ht
    rw [if_neg (by omega)]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- `V_k = C + Σ_s ρ_s/(1 − x^s)`, coefficient by coefficient. -/
theorem Vmaj_decomp (k C n : Nat) :
    Spec.Vmaj k C n = (if n = 0 then (C : Int) else 0) +
      ((Spec.tailDenoms k).map (fun s => Spec.divX s (Spec.tailNum k s) n)).sum := by
  have hlin : ∀ s, Spec.divX s (Spec.tailNum k s) n =
      Spec.divX s (fun m => if s = 1 then -Spec.unitSer m else 0) n -
        2 * (k : Int) * ((k : Int) + 1) *
          (Spec.divX s (Spec.tailNumAt k s) n - Spec.divX s (Spec.tailNumAt (k + 1) s) n) := by
    intro s
    unfold Spec.tailNum
    simp only [divX_eq_sum]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hunit : ((Spec.tailDenoms k).map
      (fun s => Spec.divX s (fun m => if s = 1 then -Spec.unitSer m else 0) n)).sum = -1 := by
    rw [sum_tailDenoms]
    simp only [divX_ite, if_true]
    rw [divX_one_neg_unit, Finset.sum_eq_zero]
    · simp
    · intro t _
      rw [if_neg (by omega)]
  simp only [hlin]
  rw [list_sum_sub_mul, hunit, sum_divX_tailNumAt k k n (by omega),
    sum_divX_tailNumAt k (k + 1) n (le_refl _)]
  unfold Spec.Vmaj
  ring

/-! ## The decomposition of `Δ_h^{u−1} G_u` -/

theorem Gser_eq (u k C : Nat) : Spec.Gser u k C = mulFPS (Spec.wArr u) (Spec.Vmaj k C) :=
  funext fun n => conv_eq_mulFPS _ _ n

theorem mulFPS_list_sum (X : FPS) (L : List Nat) (Y : Nat → FPS) (n : Nat) :
    mulFPS X (fun m => (L.map (fun s => Y s m)).sum) n =
      (L.map (fun s => mulFPS X (Y s) n)).sum := by
  induction L with
  | nil => simp [mulFPS]
  | cons s L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    simp only [mulFPS, ← Finset.sum_add_distrib, mul_add]

theorem mulFPS_const (X : FPS) (C : Int) (n : Nat) :
    mulFPS X (fun m => if m = 0 then C else 0) n = C * X n := by
  unfold mulFPS
  rw [Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp only [Nat.sub_self, if_true]
    ring
  · intro i hi
    rw [Finset.mem_range] at hi
    simp [show n - i ≠ 0 by omega]

theorem tailComp_eq (u h k s : Nat) (hh : 1 ≤ h) (hs : 1 ≤ s) :
    Spec.tailComp u h k s =
      div1Minus h (div1Minus s (mulFPS (Spec.tailPoly u h) (Spec.tailNum k s))) := by
  unfold Spec.tailComp
  rw [divX_eq_div1Minus h hh, divX_eq_div1Minus s hs, conv_fun]

theorem tail_decomp (u h k C n : Nat) (hu : 1 ≤ u) (hh : 1 ≤ h)
    (hdiv : ∀ t : Nat, t < u → h % (2 * t + 1) = 0) :
    Spec.bdiffIter h (u - 1) (Spec.Gser u k C) n =
      (C : Int) * Spec.divX h (Spec.tailPoly u h) n + Spec.tailCompSum u h k n := by
  rw [Gser_eq, bdiffIter_mulFPS, bdiffIter_wArr u h hu hh hdiv]
  have hV : Spec.Vmaj k C = fun m => (if m = 0 then (C : Int) else 0) +
      ((Spec.tailDenoms k).map (fun s => Spec.divX s (Spec.tailNum k s) m)).sum :=
    funext (Vmaj_decomp k C)
  rw [hV]
  have hsplit : mulFPS (div1Minus h (Spec.tailPoly u h)) (fun m => (if m = 0 then (C : Int) else 0) +
      ((Spec.tailDenoms k).map (fun s => Spec.divX s (Spec.tailNum k s) m)).sum) n =
      mulFPS (div1Minus h (Spec.tailPoly u h)) (fun m => if m = 0 then (C : Int) else 0) n +
        mulFPS (div1Minus h (Spec.tailPoly u h))
          (fun m => ((Spec.tailDenoms k).map (fun s => Spec.divX s (Spec.tailNum k s) m)).sum) n := by
    simp only [mulFPS, ← Finset.sum_add_distrib, mul_add]
  rw [hsplit, mulFPS_list_sum, mulFPS_const, divX_eq_div1Minus h hh]
  congr 1
  unfold Spec.tailCompSum
  apply list_sum_congr
  intro s hs
  have hs1 : 1 ≤ s := tailDenoms_pos k s hs
  rw [tailComp_eq u h k s hh hs1, divX_eq_div1Minus s hs1, div1Minus_mulFPS_right,
    div1Minus_mulFPS_left]

/-! ## Periodicity beyond the supports -/

theorem div1Minus_shift_eq (s : Nat) (hs : 1 ≤ s) (F : FPS) (m0 : Nat)
    (hF : ∀ m, m0 ≤ m → F m = 0) (n : Nat) (hn : m0 ≤ n + s) :
    div1Minus s F (n + s) = div1Minus s F n := by
  rw [div1Minus_eq_rec hs F (n + s), if_pos (by omega), hF (n + s) hn, zero_add,
    Nat.add_sub_cancel]

theorem div1Minus_shift_mul (s : Nat) (hs : 1 ≤ s) (F : FPS) (m0 : Nat)
    (hF : ∀ m, m0 ≤ m → F m = 0) (n : Nat) (hn : m0 ≤ n + s) (c : Nat) :
    div1Minus s F (n + c * s) = div1Minus s F n := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc,
      div1Minus_shift_eq s hs F m0 hF (n + c * s) (by omega), ih]

/-- For `g = (div1Minus s F)/(1 − x^h)` with `F` vanishing from `m0` on and `s ∣ L`, the
increment `g(n + L) − g(n)` is `h`-periodic for `n ≥ m0`. -/
theorem comp_incr_periodic (h s L : Nat) (hh : 1 ≤ h) (hs : 1 ≤ s) (hsL : L % s = 0) (F : FPS)
    (m0 : Nat) (hF : ∀ m, m0 ≤ m → F m = 0) (n : Nat) (hn : m0 ≤ n) :
    div1Minus h (div1Minus s F) (n + h + L) - div1Minus h (div1Minus s F) (n + h) =
      div1Minus h (div1Minus s F) (n + L) - div1Minus h (div1Minus s F) n := by
  have h1 : div1Minus h (div1Minus s F) (n + h + L) =
      div1Minus s F (n + h + L) + div1Minus h (div1Minus s F) (n + L) := by
    rw [div1Minus_eq_rec hh _ (n + h + L), if_pos (by omega),
      show n + h + L - h = n + L by omega]
  have h2 : div1Minus h (div1Minus s F) (n + h) =
      div1Minus s F (n + h) + div1Minus h (div1Minus s F) n := by
    rw [div1Minus_eq_rec hh _ (n + h), if_pos (by omega), Nat.add_sub_cancel]
  obtain ⟨c, hc⟩ : ∃ c, L = c * s :=
    ⟨L / s, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hsL)).symm⟩
  have h3 : div1Minus s F (n + h + L) = div1Minus s F (n + h) := by
    rw [hc]
    exact div1Minus_shift_mul s hs F m0 hF (n + h) (by omega) c
  rw [h1, h2, h3]
  ring

theorem comp_incr_const (g : FPS) (h L B : Nat)
    (hper : ∀ n, B ≤ n → g (n + h + L) - g (n + h) = g (n + L) - g n) (i j : Nat) :
    g (B + i + h * j + L) - g (B + i + h * j) = g (B + i + L) - g (B + i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := hper (B + i + h * j) (by omega)
    rw [show B + i + h * (j + 1) = B + i + h * j + h by ring]
    linarith

theorem comp_quasi (g : FPS) (h p B i : Nat)
    (hconst : ∀ j, g (B + i + h * j + h * p) - g (B + i + h * j) =
      g (B + i + h * p) - g (B + i)) (j q : Nat) :
    g (B + i + h * (j + q * p)) =
      g (B + i + h * j) + (q : Int) * (g (B + i + h * p) - g (B + i)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have := hconst (j + q * p)
    rw [show B + i + h * (j + (q + 1) * p) = B + i + h * (j + q * p) + h * p by ring]
    push_cast
    linarith

/-! ## Residual periods and the scale -/

theorem tailPer_pos (h s : Nat) (hs : 1 ≤ s) : 1 ≤ Spec.tailPer h s := by
  unfold Spec.tailPer
  exact Nat.div_pos (Nat.gcd_le_left h (by omega)) (Nat.gcd_pos_of_pos_left h (by omega))

theorem tailPer_mul_mod (h s : Nat) : (h * Spec.tailPer h s) % s = 0 := by
  unfold Spec.tailPer
  apply Nat.mod_eq_zero_of_dvd
  have hd := Nat.mul_dvd_mul_right (Nat.gcd_dvd_right s h) (s / Nat.gcd s h)
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left s h)] at hd

theorem tailScale_pos (h k : Nat) : 0 < Spec.tailScale h k := by
  unfold Spec.tailScale
  have key : ∀ L : List Nat, (∀ s ∈ L, 1 ≤ s) →
      0 < L.foldr (fun s acc => Nat.lcm (Spec.tailPer h s) acc) 1 := by
    intro L hL
    induction L with
    | nil => simp
    | cons s L ih =>
      rw [List.foldr_cons]
      exact Nat.lcm_pos (tailPer_pos h s (hL s (by simp))) (ih (fun x hx => hL x (by simp [hx])))
  exact key _ (fun s hs => tailDenoms_pos k s hs)

theorem tailPer_dvd_scale (h k s : Nat) (hs : s ∈ Spec.tailDenoms k) :
    Spec.tailPer h s ∣ Spec.tailScale h k := by
  unfold Spec.tailScale
  generalize Spec.tailDenoms k = L at hs
  induction L with
  | nil => simp at hs
  | cons x L ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hs with rfl | hs
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_trans (ih hs) (Nat.dvd_lcm_right _ _)

/-! ## The residue form -/

/-- Quasi-periodicity of each component: `g_s(B + i + jh) = g_s(B + i + (j mod p_s) h) +
⌊j/p_s⌋ δ_s(i)`. -/
theorem tailComp_quasi (u h k B s i j : Nat) (hu : 1 ≤ u) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (hB : u * h + Spec.tailNumDeg k ≤ B) :
    Spec.tailComp u h k s (B + i + h * j) =
      Spec.tailComp u h k s (B + i + h * (j % Spec.tailPer h s)) +
        ((j / Spec.tailPer h s : Nat) : Int) * Spec.tailDelta u h k B s i := by
  have hper : ∀ n, B ≤ n →
      Spec.tailComp u h k s (n + h + h * Spec.tailPer h s) - Spec.tailComp u h k s (n + h) =
        Spec.tailComp u h k s (n + h * Spec.tailPer h s) - Spec.tailComp u h k s n := by
    intro n hn
    rw [tailComp_eq u h k s hh hs]
    exact comp_incr_periodic h s (h * Spec.tailPer h s) hh hs (tailPer_mul_mod h s) _
      (u * h + Spec.tailNumDeg k) (F_support u h k s hu hh) n (by omega)
  have hconst := comp_incr_const (Spec.tailComp u h k s) h (h * Spec.tailPer h s) B hper i
  have hq := comp_quasi (Spec.tailComp u h k s) h (Spec.tailPer h s) B i hconst
    (j % Spec.tailPer h s) (j / Spec.tailPer h s)
  rw [show j % Spec.tailPer h s + j / Spec.tailPer h s * Spec.tailPer h s = j by
    rw [Nat.mul_comm]; exact Nat.mod_add_div j _] at hq
  unfold Spec.tailDelta
  exact hq

/-- `P_h g_s(B + i + jh) = φ_{s,i}(j mod p_s) + j (P_h/p_s) δ_s(i)`. -/
theorem tailComp_scaled (u h k B s i j : Nat) (hu : 1 ≤ u) (hh : 1 ≤ h)
    (hs : s ∈ Spec.tailDenoms k) (hB : u * h + Spec.tailNumDeg k ≤ B) :
    (Spec.tailScale h k : Int) * Spec.tailComp u h k s (B + i + h * j) =
      Spec.tailPhi u h k B s i (j % Spec.tailPer h s) +
        (j : Int) * (((Spec.tailScale h k / Spec.tailPer h s : Nat) : Int) *
          Spec.tailDelta u h k B s i) := by
  have hs1 := tailDenoms_pos k s hs
  rw [tailComp_quasi u h k B s i j hu hh hs1 hB]
  unfold Spec.tailPhi
  have hP : (Spec.tailScale h k : Int) =
      (Spec.tailPer h s : Int) * ((Spec.tailScale h k / Spec.tailPer h s : Nat) : Int) := by
    exact_mod_cast (Nat.mul_div_cancel' (tailPer_dvd_scale h k s hs)).symm
  have hj : (j : Int) = ((j % Spec.tailPer h s : Nat) : Int) +
      (Spec.tailPer h s : Int) * ((j / Spec.tailPer h s : Nat) : Int) := by
    exact_mod_cast (Nat.mod_add_div j (Spec.tailPer h s)).symm
  rw [hj, hP]
  ring

theorem tail_residue (u h k C B i j : Nat) (hu : 1 ≤ u) (hh : 1 ≤ h)
    (hdiv : ∀ t : Nat, t < u → h % (2 * t + 1) = 0) (hB : u * h + Spec.tailNumDeg k ≤ B) :
    (Spec.tailScale h k : Int) * Spec.bdiffIter h (u - 1) (Spec.Gser u k C) (B + i + h * j) =
      (Spec.tailScale h k : Int) * (C : Int) * Spec.divX h (Spec.tailPoly u h) (B + i) +
        Spec.tailPhiSum u h k B i j + (j : Int) * Spec.tailSlope u h k B i := by
  rw [tail_decomp u h k C (B + i + h * j) hu hh hdiv]
  have hBp : Spec.divX h (Spec.tailPoly u h) (B + i + h * j) =
      Spec.divX h (Spec.tailPoly u h) (B + i) := by
    rw [divX_eq_div1Minus h hh, Nat.mul_comm h j]
    have hu' : u * (h - 1) + u = u * h := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    exact div1Minus_shift_mul h hh _ (u * (h - 1) + 1)
      (fun m hm => tailPoly_support u h m (by omega)) (B + i) (by omega) j
  rw [hBp]
  unfold Spec.tailCompSum Spec.tailPhiSum Spec.tailSlope
  rw [mul_add, list_sum_mul_left,
    list_sum_congr _ _ (fun s => Spec.tailPhi u h k B s i (j % Spec.tailPer h s) +
      (j : Int) * (((Spec.tailScale h k / Spec.tailPer h s : Nat) : Int) *
        Spec.tailDelta u h k B s i))
      (fun s hs => tailComp_scaled u h k B s i j hu hh hs hB),
    list_sum_add, ← list_sum_mul_left]
  ring

/-! ## From the finite residue checks to `htail`, `G_u ≥ 0` and the majorant -/

theorem htail_of_tail_checks (u h k C B : Nat) (hu : 1 ≤ u) (hh : 1 ≤ h)
    (hdiv : ∀ t : Nat, t < u → h % (2 * t + 1) = 0) (hB : u * h + Spec.tailNumDeg k ≤ B)
    (hslope : ∀ i : Nat, i < h → Spec.tailSlope u h k B i = 0)
    (hmin : ∀ i : Nat, i < h → 0 ≤ Spec.tailMin u h k C B i) :
    ∀ n : Nat, B ≤ n → 0 ≤ Spec.bdiffIter h (u - 1) (Spec.Gser u k C) n := by
  intro n hn
  have hi : (n - B) % h < h := Nat.mod_lt _ (by omega)
  have hn' : n = B + (n - B) % h + h * ((n - B) / h) := by
    have := Nat.mod_add_div (n - B) h
    omega
  have hres := tail_residue u h k C B ((n - B) % h) ((n - B) / h) hu hh hdiv hB
  rw [hslope _ hi, mul_zero, add_zero, ← hn'] at hres
  have hP : (0 : Int) < (Spec.tailScale h k : Int) := by exact_mod_cast tailScale_pos h k
  have hge : Spec.tailMin u h k C B ((n - B) % h) ≤
      (Spec.tailScale h k : Int) * (C : Int) * Spec.divX h (Spec.tailPoly u h) (B + (n - B) % h) +
        Spec.tailPhiSum u h k B ((n - B) % h) ((n - B) / h) := by
    unfold Spec.tailMin Spec.tailPhiSum
    exact add_le_add le_rfl (list_sum_le _ _ _ (fun s hs =>
      minUpTo_le _ _ _ (Nat.mod_lt _ (tailPer_pos h s (tailDenoms_pos k s hs)))))
  have hm := hmin _ hi
  have h0 : (Spec.tailScale h k : Int) * 0 ≤
      (Spec.tailScale h k : Int) * Spec.bdiffIter h (u - 1) (Spec.Gser u k C) n := by
    rw [mul_zero]
    linarith
  exact le_of_mul_le_mul_left h0 hP

theorem Gser_nonneg_of_tail_checks (u h k C B : Nat) (hu : 1 ≤ u) (hh : 1 ≤ h)
    (hdiv : ∀ t : Nat, t < u → h % (2 * t + 1) = 0) (hB : u * h + Spec.tailNumDeg k ≤ B)
    (hslope : ∀ i : Nat, i < h → Spec.tailSlope u h k B i = 0)
    (hmin : ∀ i : Nat, i < h → 0 ≤ Spec.tailMin u h k C B i)
    (hbdry : ∀ t : Nat, 1 ≤ t → t < u - 1 → ∀ m : Nat, B - h ≤ m → m < B →
      0 ≤ Spec.bdiffIter h t (Spec.Gser u k C) m)
    (hpre : ∀ m : Nat, m < B → 0 ≤ Spec.Gser u k C m) :
    ∀ n : Nat, 0 ≤ Spec.Gser u k C n := by
  have hhB : h ≤ B := by
    have : h ≤ u * h := Nat.le_mul_of_pos_left h (by omega)
    omega
  exact CompC.nonneg_of_bdiff_cert (Spec.Gser u k C) h (u - 1) B hh hhB
    (htail_of_tail_checks u h k C B hu hh hdiv hB hslope hmin) hbdry hpre

/-! ## The convolution step for general `u`: `P V_k = (P/T_u) G_u` -/

theorem oddGe_one : partFPS (oddGeB 1) = oddPartsFPS := by
  unfold oddPartsFPS
  apply partFPS_congr
  intro a
  unfold oddGeB isOddB
  rcases Nat.mod_two_eq_zero_or_one a with h | h
  · simp [h]
  · have : 1 ≤ a := by omega
    simp [h, this]

theorem oddGe_step (u : Nat) :
    partFPS (oddGeB (2 * u + 1)) = div1Minus (2 * u + 1) (partFPS (oddGeB (2 * (u + 1) + 1))) := by
  have hodd : (2 * u + 1) % 2 = 1 := by omega
  rw [partFPS_remove_one (P := oddGeB (2 * u + 1)) (a := 2 * u + 1) (by omega)
    (by simp [oddGeB, hodd])]
  congr 1
  apply partFPS_congr
  intro x
  unfold oddGeB
  by_cases hx : x = 2 * u + 1
  · subst hx
    have : ¬ (2 * (u + 1) + 1 ≤ 2 * u + 1) := by omega
    simp [this]
  · have hne : (x != 2 * u + 1) = true := bne_iff_ne.mpr hx
    rw [hne, Bool.and_true]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · simp [h]
    · have hiff : (2 * u + 1 ≤ x ↔ 2 * (u + 1) + 1 ≤ x) := by omega
      simp [h, hiff]

/-- `P = (P/T_u) T_u`, where `P/T_u` counts the partitions into odd parts at least `2u + 1`. -/
theorem oddPartsFPS_eq_mul_wArr (u : Nat) :
    oddPartsFPS = mulFPS (partFPS (oddGeB (2 * u + 1))) (Spec.wArr u) := by
  induction u with
  | zero =>
    rw [show 2 * 0 + 1 = 1 from rfl, oddGe_one]
    show oddPartsFPS = mulFPS oddPartsFPS Spec.unitSer
    have hone : Spec.unitSer = oneFPS := rfl
    rw [hone, mulFPS_one_right]
  | succ u ih =>
    rw [ih, oddGe_step u, wArr_succ, ← div1Minus_mulFPS_left, div1Minus_mulFPS_right]

theorem mulFPS_oddParts_Vmaj (k C n : Nat) (hk : 1 ≤ k) :
    mulFPS oddPartsFPS (Spec.Vmaj k C) n =
      (C : Int) * (Spec.qodd n : Int) - (Spec.Qsum n : Int) -
        2 * (k : Int) * ((k : Int) + 1) * ((Spec.b k n : Int) - (Spec.b (k + 1) n : Int)) := by
  have h := conv_qBig_Gmaj k C n hk
  rw [conv_eq_mulFPS, Gmaj_eq, qBig_fun, ← mulFPS_assoc, ← oddPartsFPS_eq_mul] at h
  exact h

/-- The majorant `2k(k + 1) D(k, n) ≤ C q(n) − Q_1(n)` from `[x^m] G_u ≥ 0` at every `m ≤ n`,
for every `u` (the case `u = 5` is `CompCConv.compC_maj_of_Gmaj`). -/
theorem compC_maj_of_Gser (u k C n : Nat) (hk : 1 ≤ k)
    (hG : ∀ m : Nat, m ≤ n → 0 ≤ Spec.Gser u k C m) :
    2 * (k : Int) * ((k : Int) + 1) * ((Spec.b k n : Int) - (Spec.b (k + 1) n : Int)) ≤
      (C : Int) * (Spec.qodd n : Int) - (Spec.Qsum n : Int) := by
  have h := mulFPS_oddParts_Vmaj k C n hk
  rw [oddPartsFPS_eq_mul_wArr u, mulFPS_assoc, ← Gser_eq] at h
  have hnn : 0 ≤ mulFPS (partFPS (oddGeB (2 * u + 1))) (Spec.Gser u k C) n := by
    unfold mulFPS
    apply Finset.sum_nonneg
    intro i hi
    rw [Finset.mem_range] at hi
    apply mul_nonneg
    · simp only [partFPS]
      positivity
    · exact hG _ (by omega)
  linarith

theorem compC_maj_of_tail_checks (u h k C B n : Nat) (hu : 1 ≤ u) (hh : 1 ≤ h)
    (hdiv : ∀ t : Nat, t < u → h % (2 * t + 1) = 0) (hk : 1 ≤ k)
    (hB : u * h + Spec.tailNumDeg k ≤ B)
    (hslope : ∀ i : Nat, i < h → Spec.tailSlope u h k B i = 0)
    (hmin : ∀ i : Nat, i < h → 0 ≤ Spec.tailMin u h k C B i)
    (hbdry : ∀ t : Nat, 1 ≤ t → t < u - 1 → ∀ m : Nat, B - h ≤ m → m < B →
      0 ≤ Spec.bdiffIter h t (Spec.Gser u k C) m)
    (hpre : ∀ m : Nat, m < B → 0 ≤ Spec.Gser u k C m) :
    2 * (k : Int) * ((k : Int) + 1) * ((Spec.b k n : Int) - (Spec.b (k + 1) n : Int)) ≤
      (C : Int) * (Spec.qodd n : Int) - (Spec.Qsum n : Int) :=
  compC_maj_of_Gser u k C n hk fun m _ =>
    Gser_nonneg_of_tail_checks u h k C B hu hh hdiv hB hslope hmin hbdry hpre m

/-! ## The certificate's case `u = 5`, `h = 315` -/

/-- The certified series of the step-`315` certificate is the case `u = 5`. -/
theorem Gser_five : Spec.Gser 5 = Spec.Gmaj := rfl

/-- Every odd part `1, 3, 5, 7, 9` divides `315`. -/
theorem hdiv_315 : ∀ t : Nat, t < 5 → 315 % (2 * t + 1) = 0 := by decide

/-- `tail_decomp` for `G = Gmaj k C` at `h = 315`. -/
theorem tail_decomp_Gmaj (k C n : Nat) :
    Spec.bdiffIter 315 4 (Spec.Gmaj k C) n =
      (C : Int) * Spec.divX 315 (Spec.tailPoly 5 315) n + Spec.tailCompSum 5 315 k n :=
  tail_decomp 5 315 k C n (by omega) (by omega) hdiv_315

/-- `tail_residue` for `G = Gmaj k C` at `h = 315`. -/
theorem tail_residue_Gmaj (k C B i j : Nat) (hB : 5 * 315 + Spec.tailNumDeg k ≤ B) :
    (Spec.tailScale 315 k : Int) * Spec.bdiffIter 315 4 (Spec.Gmaj k C) (B + i + 315 * j) =
      (Spec.tailScale 315 k : Int) * (C : Int) * Spec.divX 315 (Spec.tailPoly 5 315) (B + i) +
        Spec.tailPhiSum 5 315 k B i j + (j : Int) * Spec.tailSlope 5 315 k B i :=
  tail_residue 5 315 k C B i j (by omega) (by omega) hdiv_315 hB

/-- The tail hypothesis `htail` of `Spec.nonneg_of_bdiff_cert` for the certified series
`G = Gmaj k C` with `h = 315` and `r = 4`, from the finite residue checks. -/
theorem htail_Gmaj_of_tail_checks (k C B : Nat) (hB : 5 * 315 + Spec.tailNumDeg k ≤ B)
    (hslope : ∀ i : Nat, i < 315 → Spec.tailSlope 5 315 k B i = 0)
    (hmin : ∀ i : Nat, i < 315 → 0 ≤ Spec.tailMin 5 315 k C B i) :
    ∀ n : Nat, B ≤ n → 0 ≤ Spec.bdiffIter 315 4 (Spec.Gmaj k C) n :=
  htail_of_tail_checks 5 315 k C B (by omega) (by omega) hdiv_315 hB hslope hmin

/-- The end-to-end chain for `G = Gmaj k C` at `h = 315`: the finite residue checks, the
boundary block of the differences of orders `1, 2, 3` and the prefix of `G` give the majorant
`2k(k + 1) D(k, n) ≤ C q(n) − Q_1(n)` (the hypothesis `hmaj` of `Spec.compC_tail_neg`). -/
theorem compC_maj_of_Gmaj_tail_checks (k C B n : Nat) (hk : 1 ≤ k)
    (hB : 5 * 315 + Spec.tailNumDeg k ≤ B)
    (hslope : ∀ i : Nat, i < 315 → Spec.tailSlope 5 315 k B i = 0)
    (hmin : ∀ i : Nat, i < 315 → 0 ≤ Spec.tailMin 5 315 k C B i)
    (hbdry : ∀ t : Nat, 1 ≤ t → t < 4 → ∀ m : Nat, B - 315 ≤ m → m < B →
      0 ≤ Spec.bdiffIter 315 t (Spec.Gmaj k C) m)
    (hpre : ∀ m : Nat, m < B → 0 ≤ Spec.Gmaj k C m) :
    2 * (k : Int) * ((k : Int) + 1) * ((Spec.b k n : Int) - (Spec.b (k + 1) n : Int)) ≤
      (C : Int) * (Spec.qodd n : Int) - (Spec.Qsum n : Int) :=
  compC_maj_of_tail_checks 5 315 k C B n (by omega) (by omega) hdiv_315 hk hB hslope hmin
    (fun t h1 h2 m hm1 hm2 => hbdry t h1 (by omega) m hm1 hm2) hpre

end OddPartHooksQuZangConjectureFails.CompCTail
