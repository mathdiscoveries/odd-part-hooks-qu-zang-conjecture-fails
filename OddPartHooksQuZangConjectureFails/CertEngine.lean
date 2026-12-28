/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.ListOps
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure-integer certificate verification engine for `OddPartHooksQuZangConjectureFails`

Proves `bands_of_checkBandCert`: whenever a finite `BandCert` passes the pure
boolean verifier `checkBandCert`, the exact margin `b k n - b (k + 1) n` has
the complete failure band `k + 3 ≤ n ≤ k + cmax k` (`n - k` odd) for EVERY
`n ≠ k + 1`, unconditionally in pure Lean 4 (`0 sorry`, `0 native_decide`,
standard 3 axioms only).

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.CertEngine

open OddPartHooksQuZangConjectureFails
open OddPartHooksQuZangConjectureFails.Core
open OddPartHooksQuZangConjectureFails.Series
open OddPartHooksQuZangConjectureFails.ListOps

/-! ## Section 1: Periodic series and `div1Minus` / `mul1Minus` identities -/

/-- Periodic `FPS` repeating the nonempty list `v`. -/
def periodicFPS (v : List Int) : FPS :=
  fun n => if v.isEmpty then 0 else v.getD (n % v.length) 0

lemma periodicFPS_eq {v : List Int} (hne : v ≠ []) (n : Nat) :
    periodicFPS v n = v.getD (n % v.length) 0 := by
  have his : v.isEmpty = false := by cases v <;> simp_all
  simp [periodicFPS, his]

lemma div1Minus_polyFPS_eq_periodic {per : Nat} (hper : 1 ≤ per) (v : List Int)
    {n : Nat} (hn : v.length ≤ n) :
    div1Minus per (polyFPS v) n = periodicFPS (periodFold per v) n := by
  have hlen : (periodFold per v).length = per := periodFold_length hper v
  have hne : periodFold per v ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; omega
  rw [periodicFPS_eq hne, hlen, getD_periodFold hper v (Nat.mod_lt n (by omega))]
  unfold div1Minus mulFPS geomFPS polyFPS
  have h1 : ∑ i ∈ Finset.range (n + 1),
      (if 1 ≤ per ∧ per ∣ i then (1 : Int) else 0) * v.getD (n - i) 0 =
      ∑ i ∈ (Finset.range (n + 1)).filter (fun i => per ∣ i), v.getD (n - i) 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hper]
  rw [h1]
  have h2 : ∑ i ∈ (Finset.range (n + 1)).filter (fun i => per ∣ i), v.getD (n - i) 0 =
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j % per = n % per), v.getD j 0 := by
    refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      refine ⟨by omega, ?_⟩
      rcases hi.2 with ⟨q, rfl⟩
      have hsub : n - per * q + per * q = n := by omega
      have hmod := congrArg (· % per) hsub
      rw [Nat.add_mul_mod_self_left] at hmod
      exact hmod
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨n - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      have hjle : j ≤ n := by omega
      have h1 : (n - j) % per = 0 := by
        have hq1 := Nat.div_add_mod n per
        have hq2 := Nat.div_add_mod j per
        have hdiff : n - j = per * (n / per - j / per) := by
          rw [Nat.mul_sub]; omega
        rw [hdiff, Nat.mul_mod_right]
      exact Nat.dvd_of_mod_eq_zero h1
    · intro _ _; rfl
  rw [h2]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨by omega, hj.2⟩
  · intro j hj hnot
    simp only [Finset.mem_filter, Finset.mem_range] at hj hnot
    have hge : v.length ≤ j := by
      by_contra hlt; exact hnot ⟨by omega, hj.2⟩
    exact getD_eq_zero_of_ge hge

lemma mul1Minus_periodicFPS {a : Nat} {v : List Int} (hne : v ≠ []) {n : Nat} (hn : a ≤ n) :
    mul1Minus a (periodicFPS v) n = periodicFPS (cycMul1Minus a v) n := by
  have hpos : 0 < v.length := List.length_pos_of_ne_nil hne
  have hlen : (cycMul1Minus a v).length = v.length := cycMul1Minus_length a v
  have hne' : cycMul1Minus a v ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; omega
  unfold mul1Minus
  simp only [hn, ↓reduceIte, periodicFPS_eq hne, periodicFPS_eq hne', hlen]
  rw [getD_cycMul1Minus hne (Nat.mod_lt n hpos)]
  congr 2
  have hmod : (n - a) % v.length = (n % v.length + v.length - a % v.length) % v.length := by
    have h1 : (n - a) + a = n := by omega
    have h2 : ((n - a) % v.length + a % v.length) % v.length = n % v.length := by
      rw [← Nat.add_mod, h1]
    have hlt1 : (n - a) % v.length < v.length := Nat.mod_lt _ hpos
    have hlt2 : a % v.length < v.length := Nat.mod_lt _ hpos
    have hlt3 : n % v.length < v.length := Nat.mod_lt _ hpos
    by_cases hle : a % v.length ≤ n % v.length
    · have heq : (n - a) % v.length = n % v.length - a % v.length := by
        by_cases hsum : (n - a) % v.length + a % v.length < v.length
        · rw [Nat.mod_eq_of_lt hsum] at h2; omega
        · have hsub : (n - a) % v.length + a % v.length - v.length < v.length := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at h2; omega
      have h3 : n % v.length + v.length - a % v.length = (n % v.length - a % v.length) + v.length := by omega
      rw [heq, h3, Nat.add_mod_right, Nat.mod_eq_of_lt (show n % v.length - a % v.length < v.length by omega)]
    · have heq : (n - a) % v.length = n % v.length + v.length - a % v.length := by
        by_cases hsum : (n - a) % v.length + a % v.length < v.length
        · rw [Nat.mod_eq_of_lt hsum] at h2; omega
        · have hsub : (n - a) % v.length + a % v.length - v.length < v.length := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at h2; omega
      rw [heq, Nat.mod_eq_of_lt (show n % v.length + v.length - a % v.length < v.length by omega)]
  exact hmod

lemma foldr_mul1Minus_periodicFPS : ∀ (S : List Nat) {v : List Int}, v ≠ [] →
    ∀ {n : Nat}, S.sum ≤ n →
    S.foldr mul1Minus (periodicFPS v) n = periodicFPS (S.foldr cycMul1Minus v) n
  | [], _, _, _, _ => rfl
  | a :: S, v, hne, n, hn => by
    simp only [List.foldr_cons, List.sum_cons] at hn ⊢
    have hlen : (S.foldr cycMul1Minus v).length = v.length := by
      clear hn
      induction S with
      | nil => rfl
      | cons b T ih => simp only [List.foldr_cons, cycMul1Minus_length, ih]
    have hne' : S.foldr cycMul1Minus v ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen; exact hne (List.eq_nil_of_length_eq_zero hlen.symm)
    have h1 := foldr_mul1Minus_periodicFPS S hne (n := n) (by omega)
    have h2 := foldr_mul1Minus_periodicFPS S hne (n := n - a) (by omega)
    have han : a ≤ n := by omega
    have hstep : mul1Minus a (S.foldr mul1Minus (periodicFPS v)) n =
        S.foldr mul1Minus (periodicFPS v) n - S.foldr mul1Minus (periodicFPS v) (n - a) := by
      unfold mul1Minus; simp [han]
    rw [hstep, h1, h2]
    have h3 := mul1Minus_periodicFPS (a := a) hne' han
    unfold mul1Minus at h3
    simpa [han] using h3

lemma foldr_mul1Minus_div1Minus : ∀ (S : List Nat) (f : FPS),
    (∀ a ∈ S, 1 ≤ a) →
    S.foldr mul1Minus (S.foldr div1Minus f) = f
  | [], _, _ => rfl
  | a :: S, f, hall => by
    simp only [List.foldr_cons]
    have ha := hall a (by simp)
    have hcomm : ∀ (T : List Nat) (g : FPS),
        T.foldr mul1Minus (div1Minus a g) = div1Minus a (T.foldr mul1Minus g) := by
      intro T; induction T with
      | nil => intro _; rfl
      | cons b T ih =>
        intro g; simp only [List.foldr_cons]
        rw [ih, div1Minus, mul1Minus_mulFPS_right]; rfl
    rw [hcomm, mul1Minus_div1Minus ha]
    exact foldr_mul1Minus_div1Minus S f (fun b hb => hall b (List.mem_cons_of_mem a hb))

lemma foldr_mul1Minus_sub (S : List Nat) (f g : FPS) :
    S.foldr mul1Minus (subFPS f g) = subFPS (S.foldr mul1Minus f) (S.foldr mul1Minus g) := by
  induction S with
  | nil => rfl
  | cons a T ih => simp only [List.foldr_cons, ih, mul1Minus_sub]

lemma foldr_mul1Minus_scale (S : List Nat) (c : Int) (f : FPS) :
    S.foldr mul1Minus (scaleFPS c f) = scaleFPS c (S.foldr mul1Minus f) := by
  induction S with
  | nil => rfl
  | cons a T ih => simp only [List.foldr_cons, ih, mul1Minus_scale]

lemma foldr_mul1Minus_finset_sum {ι : Type*} (S : List Nat) (I : Finset ι) (F : ι → FPS) :
    S.foldr mul1Minus (fun n => ∑ x ∈ I, F x n) = fun n => ∑ x ∈ I, S.foldr mul1Minus (F x) n := by
  induction S with
  | nil => rfl
  | cons a T ih =>
    simp only [List.foldr_cons, ih]
    funext n
    unfold mul1Minus
    split_ifs <;> simp [Finset.sum_sub_distrib]

/-! ## Section 2: `K`-step finite differences, telescoping, and Newton monotonicity -/

def diffK (K : Nat) (f : FPS) : FPS := fun n => f (n + K) - f n

def diffKIter (K : Nat) : Nat → FPS → FPS
  | 0, f => f
  | d + 1, f => diffK K (diffKIter K d f)

lemma diffKIter_comm_diffK (K d : Nat) (f : FPS) :
    diffKIter K d (diffK K f) = diffKIter K (d + 1) f := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [diffKIter, ih]

lemma diffKIter_finset_sum {ι : Type*} (K d : Nat) (I : Finset ι) (F : ι → FPS) :
    diffKIter K d (fun n => ∑ x ∈ I, F x n) = fun n => ∑ x ∈ I, diffKIter K d (F x) n := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [diffKIter, ih]
    funext n
    unfold diffK
    rw [Finset.sum_sub_distrib]

lemma diffKIter_shift_right (K d s : Nat) (f : FPS) (n : Nat) :
    diffKIter K d (fun m => f (m + s)) n = diffKIter K d f (n + s) := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    simp only [diffKIter, diffK, ih]
    rw [show n + K + s = n + s + K by omega]

/-- **Telescoping identity**: for `1 ≤ a` and `a ∣ K`,
`f(n + K) - f(n) = ∑_{t=0}^{K/a - 1} mul1Minus a f (n + (t + 1) * a)` for EVERY `n : Nat`. -/
lemma diffK_eq_sum_mul1Minus {K a : Nat} (ha : 1 ≤ a) (hdvd : a ∣ K) (f : FPS) (n : Nat) :
    diffK K f n = ∑ t ∈ Finset.range (K / a), mul1Minus a f (n + (t + 1) * a) := by
  unfold diffK
  have hq : K / a * a = K := Nat.div_mul_cancel hdvd
  suffices ∀ m : Nat, f (n + m * a) - f n =
      ∑ t ∈ Finset.range m, mul1Minus a f (n + (t + 1) * a) by
    simpa [hq] using this (K / a)
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold mul1Minus
    have hle : a ≤ n + (m + 1) * a := by
      have : a ≤ (m + 1) * a := Nat.le_mul_of_pos_left a (Nat.succ_pos m)
      omega
    have hsub : n + (m + 1) * a - a = n + m * a := by
      rw [Nat.succ_mul]; omega
    simp only [hle, ↓reduceIte, hsub]
    ring

lemma diffKIter_succ_of_mul1Minus {K a d M : Nat} (ha : 1 ≤ a) (hdvd : a ∣ K) {f : FPS}
    (h0 : ∀ n, M ≤ n → diffKIter K d (mul1Minus a f) n = 0) :
    ∀ n, M ≤ n → diffKIter K (d + 1) f n = 0 := by
  intro n hn
  rw [← diffKIter_comm_diffK]
  have hfun : diffK K f = fun m => ∑ t ∈ Finset.range (K / a), mul1Minus a f (m + (t + 1) * a) := by
    funext m; exact diffK_eq_sum_mul1Minus ha hdvd f m
  rw [hfun, diffKIter_finset_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [diffKIter_shift_right]
  exact h0 (n + (t + 1) * a) (by omega)

theorem diffKIter_foldr_mul1Minus_eq_zero {K M : Nat} :
    ∀ (S : List Nat) {f : FPS},
      (∀ a ∈ S, 1 ≤ a ∧ a ∣ K) →
      (∀ n, M ≤ n → diffK K (S.foldr mul1Minus f) n = 0) →
      ∀ n, M ≤ n → diffKIter K (S.length + 1) f n = 0
  | [], f, _, h0, n, hn => by simpa [diffKIter] using h0 n hn
  | a :: S, f, hall, h0, n, hn => by
    simp only [List.foldr_cons] at h0
    simp only [List.length_cons]
    have ha := hall a (by simp)
    have hcomm : ∀ (T : List Nat) (g : FPS),
        mul1Minus a (T.foldr mul1Minus g) = T.foldr mul1Minus (mul1Minus a g) := by
      intro T; induction T with
      | nil => intro _; rfl
      | cons b T ih => intro g; simp only [List.foldr_cons, mul1Minus_comm a b, ih]
    rw [hcomm] at h0
    have hrec := diffKIter_foldr_mul1Minus_eq_zero S (f := mul1Minus a f)
      (fun b hb => hall b (List.mem_cons_of_mem a hb)) h0
    exact diffKIter_succ_of_mul1Minus ha.1 ha.2 hrec n hn

/-- One-step forward difference on `Nat → Int`. -/
def diff1 (s : Nat → Int) : Nat → Int := fun j => s (j + 1) - s j

def diff1Iter : Nat → (Nat → Int) → (Nat → Int)
  | 0, s => s
  | d + 1, s => diff1 (diff1Iter d s)

lemma diff1Iter_comm (d : Nat) (s : Nat → Int) :
    diff1Iter d (diff1 s) = diff1Iter (d + 1) s := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [diff1Iter, ih]

lemma diff1Iter_eq_diffKIter (K n0 : Nat) (f : FPS) :
    ∀ (d j : Nat), diff1Iter d (fun t => f (n0 + K * t)) j = diffKIter K d f (n0 + K * j)
  | 0, _ => rfl
  | d + 1, j => by
    simp only [diff1Iter, diff1, diffKIter, diffK, diff1Iter_eq_diffKIter K n0 f d]
    rw [show n0 + K * (j + 1) = n0 + K * j + K by ring]

/-- **Newton monotonicity**: if `Δ^{p+1} s ≡ 0` and `Δ^m s(0) ≥ 0` for `1 ≤ m ≤ p`,
then `s(0) ≤ s(j)` for all `j : Nat`. -/
theorem newton_ge_zero_val : ∀ (p : Nat) (s : Nat → Int),
    (∀ j, diff1Iter (p + 1) s j = 0) →
    (∀ m, 1 ≤ m → m ≤ p → 0 ≤ diff1Iter m s 0) →
    ∀ j, s 0 ≤ s j
  | 0, s, h0, _, j => by
    induction j with
    | zero => exact le_refl _
    | succ j ih =>
      have h := h0 j
      simp only [diff1Iter, diff1] at h
      linarith
  | p + 1, s, h0, hpos, j => by
    have hdiff_ge : ∀ t, diff1 s 0 ≤ diff1 s t := by
      refine newton_ge_zero_val p (diff1 s) ?_ ?_
      · intro t; rw [diff1Iter_comm]; exact h0 t
      · intro m hm1 hm2; rw [diff1Iter_comm]; exact hpos (m + 1) (by omega) (by omega)
    have h1 : 0 ≤ diff1 s 0 := hpos 1 (by omega) (by omega)
    induction j with
    | zero => exact le_refl _
    | succ j ih =>
      have hstep : 0 ≤ s (j + 1) - s j := le_trans h1 (hdiff_ge j)
      linarith

/-! ## Section 3: Monotone-chain threshold lemma -/

theorem div1Minus_ge_of_window {a Z W : Nat} {thresh : Int} {f : FPS}
    (ha : 1 ≤ a) (hf : ∀ n, Z ≤ n → 0 ≤ f n) (hZW : Z ≤ W)
    (hwin : ∀ n, W ≤ n → n < W + a → thresh ≤ div1Minus a f n) :
    ∀ n, W ≤ n → thresh ≤ div1Minus a f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hlt : n < W + a
    · exact hwin n hn hlt
    · rw [div1Minus_eq_rec ha f n]
      have han : a ≤ n := by omega
      simp only [han, ↓reduceIte]
      have hfn : 0 ≤ f n := hf n (by omega)
      have hprev : thresh ≤ div1Minus a f (n - a) := ih (n - a) (by omega) (by omega)
      linarith

/-! ## Section 4: Parity-aware part-peeling transfer lemma and finite prefix -/

/-- Part-peeling bound: every nonempty partition into odd parts `≥ u` peels off its head part `a ≥ u`. -/
lemma partFPS_oddGe_peel_le {u m : Nat} (hu : 1 ≤ u) (hm : 1 ≤ m) :
    partFPS (oddGeB u) m ≤
      ∑ a ∈ (Finset.range (m + 1)).filter (fun a => a % 2 = 1 ∧ u ≤ a),
        partFPS (oddGeB u) (m - a) := by
  unfold partFPS
  norm_cast
  let big : List (List Nat) :=
    ((List.range (m + 1)).filter (fun a => a % 2 == 1 && decide (u ≤ a))).flatMap
      (fun a => (partsList (oddGeB u) (m - a) (m - a) (m - a)).map (a :: ·))
  have hsub : ∀ l ∈ partsList (oddGeB u) m m m, l ∈ big := by
    intro l hl
    rcases mem_partsList_top.mp hl with ⟨hpw, hall, hsum⟩
    cases l with
    | nil => simp at hsum; omega
    | cons a tl =>
      rcases pairwise_ge_cons.mp hpw with ⟨_, hpw'⟩
      have ha := hall a (by simp)
      simp only [oddGeB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
      simp only [List.sum_cons] at hsum
      simp only [big, List.mem_flatMap, List.mem_filter, List.mem_range, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq, List.mem_map]
      refine ⟨a, ⟨by omega, ha.2.1, ha.2.2⟩, tl, ?_, rfl⟩
      rw [mem_partsList_top]
      exact ⟨hpw', fun b hb => hall b (List.mem_cons_of_mem a hb), by omega⟩
  have hle : (partsList (oddGeB u) m m m).length ≤ big.length :=
    ((nodup_partsList (oddGeB u) m m m).subperm hsub).length_le
  have hbig : big.length =
      ∑ a ∈ (Finset.range (m + 1)).filter (fun a => a % 2 = 1 ∧ u ≤ a),
        (partsList (oddGeB u) (m - a) (m - a) (m - a)).length := by
    unfold big
    rw [List.length_flatMap]
    have hmap : (((List.range (m + 1)).filter (fun a => a % 2 == 1 && decide (u ≤ a))).map
        (fun a => ((partsList (oddGeB u) (m - a) (m - a) (m - a)).map (a :: ·)).length)) =
        (((List.range (m + 1)).filter (fun a => a % 2 == 1 && decide (u ≤ a))).map
          (fun a => (partsList (oddGeB u) (m - a) (m - a) (m - a)).length)) := by
      apply List.map_congr_left; intro a _; exact List.length_map _
    rw [hmap]
    have hfilt : (List.range (m + 1)).filter (fun a => a % 2 == 1 && decide (u ≤ a)) =
        (List.range (m + 1)).filter (fun a => decide (a % 2 = 1 ∧ u ≤ a)) := by
      apply List.filter_congr; intro a _
      by_cases h1 : a % 2 = 1 <;> by_cases h2 : u ≤ a <;> simp [h1, h2]
    rw [hfilt]
    have hsum_eq : ∀ (L : List Nat) (p : Nat → Prop) [DecidablePred p] (g : Nat → Nat),
        L.Nodup → ((L.filter (fun x => decide (p x))).map g).sum =
          ∑ x ∈ L.toFinset.filter p, g x := by
      intro L p _ g hnd
      induction L with
      | nil => simp
      | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        rw [List.filter_cons, List.toFinset_cons]
        by_cases hp : p x
        · simp only [hp, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
          have hmem : x ∉ xs.toFinset.filter p := by simp [hnd.1]
          have hfi : (insert x xs.toFinset).filter p = insert x (xs.toFinset.filter p) := by
            ext y; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hy, hpy⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hy, hpy⟩
            · rintro (rfl | ⟨hy, hpy⟩)
              · exact ⟨Or.inl rfl, hp⟩
              · exact ⟨Or.inr hy, hpy⟩
          rw [hfi, Finset.sum_insert hmem, ih hnd.2]
        · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hfi : (insert x xs.toFinset).filter p = xs.toFinset.filter p := by
            ext y; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hy, hpy⟩
              · exact absurd hpy hp
              · exact ⟨hy, hpy⟩
            · rintro ⟨hy, hpy⟩; exact ⟨Or.inr hy, hpy⟩
          rw [hfi, ih hnd.2]
    rw [hsum_eq (List.range (m + 1)) (fun a => a % 2 = 1 ∧ u ≤ a) _ List.nodup_range]
    have htf : (List.range (m + 1)).toFinset = Finset.range (m + 1) := by
      ext x; simp
    rw [htf]
  omega

/-- **Parity-aware transfer theorem**: if all negative indices `r` of `F` lie in `0..Dlim`,
are odd, are `≥ minNeg`, have `∑ (-F r) ≤ A`, and `F s ≥ A` for all even `s ≥ minNeg + u`,
then `mulFPS (partFPS (oddGeB u)) F n ≥ 0` for EVERY `n > Dlim`. -/
theorem transfer_nonneg {F : FPS} {u Dlim minNeg : Nat} {A : Int}
    (hu : 1 ≤ u) (hA : 0 ≤ A)
    (hF_hi : ∀ n, Dlim < n → 0 ≤ F n)
    (hneg_odd : ∀ r, r ≤ Dlim → F r < 0 → r % 2 = 1)
    (hneg_min : ∀ r, r ≤ Dlim → F r < 0 → minNeg ≤ r)
    (hsum_neg : (∑ r ∈ (Finset.range (Dlim + 1)).filter (fun r => F r < 0), -F r) ≤ A)
    (hF_even : ∀ s, minNeg + u ≤ s → s % 2 = 0 → A ≤ F s) :
    ∀ n, Dlim < n → 0 ≤ mulFPS (partFPS (oddGeB u)) F n := by
  intro n hn
  set P := partFPS (oddGeB u)
  have hP_nonneg : ∀ m, 0 ≤ P m := fun m => by unfold P partFPS; omega
  have hmul : mulFPS P F n = ∑ m ∈ Finset.range (n + 1), P (n - m) * F m := by
    rw [mulFPS_comm]
    unfold mulFPS
    refine Finset.sum_congr rfl fun m _ => mul_comm _ _
  rw [hmul]
  set neg := (Finset.range (Dlim + 1)).filter (fun r => F r < 0)
  set S_even := (Finset.range (n + 1)).filter (fun s => minNeg + u ≤ s ∧ s % 2 = 0)
  have hneg_sub : neg ⊆ Finset.range (n + 1) := fun r hr => by
    simp only [neg, Finset.mem_filter, Finset.mem_range] at hr ⊢; omega
  have hdisj : Disjoint neg S_even := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [neg, S_even, Finset.mem_filter, Finset.mem_range] at hx1 hx2
    have hodd := hneg_odd x (by omega) hx1.2
    omega
  -- For every m ∈ range (n + 1) \ (neg ∪ S_even), P(n - m) * F m ≥ 0
  have hrest_nonneg : ∀ m ∈ Finset.range (n + 1), m ∉ neg → 0 ≤ P (n - m) * F m := by
    intro m hm hnot
    have hFm : 0 ≤ F m := by
      by_cases hmd : m ≤ Dlim
      · by_contra hlt
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩)
      · exact hF_hi m (by omega)
    exact mul_nonneg (hP_nonneg (n - m)) hFm
  -- Step 1: ∑_{m ∈ range (n+1)} ≥ ∑_{s ∈ S_even} + ∑_{r ∈ neg}
  have hsplit : ∑ m ∈ Finset.range (n + 1), P (n - m) * F m ≥
      (∑ s ∈ S_even, P (n - s) * F s) + (∑ r ∈ neg, P (n - r) * F r) := by
    have hunion_sub : neg ∪ S_even ⊆ Finset.range (n + 1) :=
      Finset.union_subset hneg_sub (Finset.filter_subset _ _)
    rw [← Finset.sum_sdiff hunion_sub, Finset.sum_union hdisj]
    have hsdiff : 0 ≤ ∑ m ∈ Finset.range (n + 1) \ (neg ∪ S_even), P (n - m) * F m := by
      refine Finset.sum_nonneg fun m hm => ?_
      rw [Finset.mem_sdiff] at hm
      exact hrest_nonneg m hm.1 (fun h => hm.2 (Finset.mem_union_left _ h))
    linarith
  -- Step 2: ∑_{s ∈ S_even} P(n - s) * F s ≥ A * ∑_{s ∈ S_even} P(n - s)
  have hS_ge : A * (∑ s ∈ S_even, P (n - s)) ≤ ∑ s ∈ S_even, P (n - s) * F s := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    simp only [S_even, Finset.mem_filter] at hs
    have hFs := hF_even s hs.2.1 hs.2.2
    have hPs := hP_nonneg (n - s)
    nlinarith
  -- Step 3: For each r ∈ neg, P(n - r) ≤ ∑_{s ∈ S_even} P(n - s)
  have hP_le : ∀ r ∈ neg, P (n - r) ≤ ∑ s ∈ S_even, P (n - s) := by
    intro r hr
    simp only [neg, Finset.mem_filter, Finset.mem_range] at hr
    have hr_odd := hneg_odd r (by omega) hr.2
    have hr_min := hneg_min r (by omega) hr.2
    have hpeel := partFPS_oddGe_peel_le (u := u) (m := n - r) hu (by omega)
    refine le_trans hpeel ?_
    have hmap : ∑ a ∈ (Finset.range (n - r + 1)).filter (fun a => a % 2 = 1 ∧ u ≤ a),
        P (n - r - a) =
        ∑ s ∈ ((Finset.range (n - r + 1)).filter (fun a => a % 2 = 1 ∧ u ≤ a)).image (fun a => r + a),
          P (n - s) := by
      rw [Finset.sum_image (fun a₁ _ a₂ _ h => by omega)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Nat.sub_sub]
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun s _ _ => hP_nonneg (n - s))
    intro s hs
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hs
    rcases hs with ⟨a, ⟨ha_lt, ha_odd, ha_u⟩, rfl⟩
    simp only [S_even, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega, by omega⟩
  -- Step 4: ∑_{r ∈ neg} P(n - r) * (-F r) ≤ A * ∑_{s ∈ S_even} P(n - s)
  have hneg_le : ∑ r ∈ neg, P (n - r) * (-F r) ≤ A * (∑ s ∈ S_even, P (n - s)) := by
    have h1 : ∑ r ∈ neg, P (n - r) * (-F r) ≤
        ∑ r ∈ neg, (∑ s ∈ S_even, P (n - s)) * (-F r) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hFr : 0 ≤ -F r := by
        simp only [neg, Finset.mem_filter] at hr; linarith
      exact mul_le_mul_of_nonneg_right (hP_le r hr) hFr
    rw [← Finset.mul_sum] at h1
    have hS_nn : 0 ≤ ∑ s ∈ S_even, P (n - s) := Finset.sum_nonneg fun s _ => hP_nonneg (n - s)
    have h2 : (∑ s ∈ S_even, P (n - s)) * (∑ r ∈ neg, -F r) ≤
        (∑ s ∈ S_even, P (n - s)) * A :=
      mul_le_mul_of_nonneg_left hsum_neg hS_nn
    linarith
  have hneg_eq : ∑ r ∈ neg, P (n - r) * F r = -(∑ r ∈ neg, P (n - r) * (-F r)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  linarith

/-- Odd integers `a` with `u ≤ a ≤ Dlim` (assuming `u` is odd). -/
def oddRange (u Dlim : Nat) : List Nat :=
  if Dlim < u then []
  else (List.range ((Dlim - u) / 2 + 1)).map (fun i => u + 2 * i)

lemma nodup_oddRange (u Dlim : Nat) : (oddRange u Dlim).Nodup := by
  unfold oddRange
  split_ifs
  · simp
  · exact List.nodup_range.map (fun _ _ h => by omega)

lemma mem_oddRange {u Dlim a : Nat} (hu : u % 2 = 1) :
    a ∈ oddRange u Dlim ↔ a % 2 = 1 ∧ u ≤ a ∧ a ≤ Dlim := by
  unfold oddRange
  split_ifs with hlt
  · simp; omega
  · simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · rintro ⟨ha, h1, h2⟩; exact ⟨(a - u) / 2, by omega, by omega⟩

/-- Exact finite-prefix equality: for odd `u` and `n ≤ Dlim`, `mulFPS (partFPS (oddGeB u)) F n`
equals `(oddRange u Dlim).foldr div1Minus F n`. -/
theorem mulFPS_oddGe_eq_prefix {u Dlim : Nat} (hu : u % 2 = 1) (F : FPS) {n : Nat} (hn : n ≤ Dlim) :
    mulFPS (partFPS (oddGeB u)) F n = (oddRange u Dlim).foldr div1Minus F n := by
  have hrem := partFPS_remove_list (P := oddGeB u) (oddRange u Dlim) (nodup_oddRange u Dlim)
    (fun a ha => by
      rcases (mem_oddRange hu).mp ha with ⟨ha_odd, h1, _⟩
      exact ⟨by omega, by unfold oddGeB; simp [ha_odd, h1]⟩)
  rw [hrem]
  have hfold_mul : ∀ (S : List Nat) (g : FPS),
      mulFPS (S.foldr div1Minus g) F = S.foldr div1Minus (mulFPS g F) := by
    intro S g
    induction S with
    | nil => rfl
    | cons a T ih =>
      simp only [List.foldr_cons]
      rw [← div1Minus_mulFPS_left, ih]
  rw [hfold_mul]
  set Q : Nat → Bool := fun x => oddGeB u x && !(x ∈ oddRange u Dlim)
  have hQ_eq : ∀ m ≤ Dlim, partFPS Q m = oneFPS m := by
    intro m hm
    cases m with
    | zero =>
      unfold partFPS oneFPS partsList; simp
    | succ m =>
      unfold partFPS oneFPS
      have hnil : partsList Q (m + 1) (m + 1) (m + 1) = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro l hl
        rcases mem_partsList_top.mp hl with ⟨_, hall, hsum⟩
        cases l with
        | nil => simp at hsum
        | cons a tl =>
          have ha := (hall a (by simp)).2
          simp only [Q, oddGeB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            Bool.not_eq_true', decide_eq_false_iff_not, mem_oddRange hu] at ha
          simp only [List.sum_cons] at hsum
          exact ha.2 ⟨ha.1.1, ha.1.2, by omega⟩
      simp [hnil]
  have hmul_eq : ∀ m ≤ Dlim, mulFPS (partFPS Q) F m = F m := by
    intro m hm
    have h1 : mulFPS (partFPS Q) F m = mulFPS oneFPS F m := by
      unfold mulFPS
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hQ_eq i (by omega)]
    rw [h1, mulFPS_one_left]
  -- Causal agreement under foldr div1Minus on prefix ≤ Dlim
  have hcausal : ∀ (S : List Nat) (g₁ g₂ : FPS),
      (∀ a ∈ S, 1 ≤ a) → (∀ m ≤ Dlim, g₁ m = g₂ m) →
      ∀ m ≤ Dlim, S.foldr div1Minus g₁ m = S.foldr div1Minus g₂ m := by
    intro S g₁ g₂ hall heq
    induction S with
    | nil => exact heq
    | cons a T ih =>
      intro m hm
      simp only [List.foldr_cons]
      have hT := ih (fun b hb => hall b (List.mem_cons_of_mem a hb))
      change ∑ i ∈ Finset.range (m + 1), geomFPS a i * (T.foldr div1Minus g₁) (m - i) =
        ∑ i ∈ Finset.range (m + 1), geomFPS a i * (T.foldr div1Minus g₂) (m - i)
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hT (m - i) (by omega)]
  exact hcausal (oddRange u Dlim) (mulFPS (partFPS Q) F) F
    (fun a ha => by rcases (mem_oddRange hu).mp ha with ⟨ha_odd, _, _⟩; omega)
    hmul_eq n hn

/-! ## Section 5: Pure-integer `BandCert`, boolean checker `checkBandCert`, and soundness -/

/-- Pure-integer certificate for a single even hook length `k`. -/
structure BandCert where
  k : Nat
  u : Nat
  base : List Nat
  K : Nat
  J : Nat
  D_scale : Int
  j0 : Nat
  minW : Int
  w_int : List (Nat × List Int)
  WA : Nat
  TA : Nat
  A : Int
  Dlim : Nat

/-- All odd numbers strictly less than `u` (assuming `u` odd). -/
def oddLtList (u : Nat) : List Nat :=
  (List.range (u / 2)).map (fun i => 2 * i + 1)

lemma nodup_oddLtList (u : Nat) : (oddLtList u).Nodup :=
  List.nodup_range.map (fun _ _ h => by omega)

lemma mem_oddLtList {u a : Nat} (hu : u % 2 = 1) :
    a ∈ oddLtList u ↔ a % 2 = 1 ∧ a < u := by
  unfold oddLtList
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨ha, hlt⟩; exact ⟨a / 2, by omega, by omega⟩

/-- Check `v` is `K`-periodic (`v == rotateLeft K v`). -/
def checkPeriodicK (K : Nat) (v : List Int) : Bool :=
  v == rotateLeft K v

lemma periodic_of_checkPeriodicK {K : Nat} {v : List Int} (hne : v ≠ [])
    (h : checkPeriodicK K v = true) (n : Nat) :
    periodicFPS v (n + K) = periodicFPS v n := by
  unfold checkPeriodicK at h
  have heq : v = rotateLeft K v := eq_of_beq h
  have hpos : 0 < v.length := List.length_pos_of_ne_nil hne
  rw [periodicFPS_eq hne, periodicFPS_eq hne]
  have hr : n % v.length < v.length := Nat.mod_lt n hpos
  have hget := congrArg (fun l => l.getD (n % v.length) 0) heq
  rw [getD_rotateLeft hne hr] at hget
  rw [hget]
  congr 1
  simp [Nat.add_mod]

private lemma periodicFPS_mod_K {K : Nat} (hK : 1 ≤ K) {v : List Int} (hne : v ≠ [])
    (h : checkPeriodicK K v = true) (n : Nat) :
    periodicFPS v n = periodicFPS v (n % K) := by
  have hstep : ∀ q r, periodicFPS v (r + K * q) = periodicFPS v r := by
    intro q; induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show r + K * (q + 1) = (r + K * q) + K by ring,
        periodic_of_checkPeriodicK hne h, ih r]
  have hdm : n % K + K * (n / K) = n := by
    have := Nat.div_add_mod n K; omega
  conv_lhs => rw [← hdm]
  exact hstep (n / K) (n % K)

private lemma periodicFPS_repeatToLen_K {K : Nat} (hK : 1 ≤ K) {v : List Int} (hne : v ≠ [])
    (h : checkPeriodicK K v = true) (n : Nat) :
    periodicFPS (repeatToLen K v) n = periodicFPS v n := by
  have hr_len : (repeatToLen K v).length = K := repeatToLen_length K v
  have hr_ne : repeatToLen K v ≠ [] := by
    intro hem; rw [hem] at hr_len; simp at hr_len; omega
  rw [periodicFPS_eq hr_ne, hr_len, getD_repeatToLen hne K (Nat.mod_lt n (by omega)),
    ← periodicFPS_eq hne, ← periodicFPS_mod_K hK hne h n]

private lemma periodicFPS_addList_eq {K : Nat} (hK : 1 ≤ K) {xs ys : List Int}
    (hx : xs.length = K) (hy : ys.length = K) (n : Nat) :
    periodicFPS (addList xs ys) n = periodicFPS xs n + periodicFPS ys n := by
  have hxy : (addList xs ys).length = K := by rw [addList_length, hx, hy, Nat.max_self]
  have hx_ne : xs ≠ [] := by intro h; rw [h] at hx; simp at hx; omega
  have hy_ne : ys ≠ [] := by intro h; rw [h] at hy; simp at hy; omega
  have hxy_ne : addList xs ys ≠ [] := by intro h; rw [h] at hxy; simp at hxy; omega
  rw [periodicFPS_eq hxy_ne, periodicFPS_eq hx_ne, periodicFPS_eq hy_ne, hxy, hx, hy]
  exact congrFun (polyFPS_addList xs ys) (n % K)

private lemma periodicFPS_replicate_zero {K : Nat} (hK : 1 ≤ K) (n : Nat) :
    periodicFPS (List.replicate K 0) n = 0 := by
  have hne : List.replicate K (0 : Int) ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  rw [periodicFPS_eq hne, List.length_replicate,
    getD_eq_getElem_int (by simp; exact Nat.mod_lt n (by omega)), List.getElem_replicate]

private lemma foldr_mul1Minus_shift : ∀ (S : List Nat) (s : Nat) (f : FPS) {t : Nat},
    S.sum ≤ t →
    S.foldr mul1Minus (fun u => f (s + u)) t = S.foldr mul1Minus f (s + t)
  | [], _, _, _, _ => rfl
  | a :: S, s, f, t, ht => by
    simp only [List.foldr_cons, List.sum_cons] at ht ⊢
    change (S.foldr mul1Minus (fun u => f (s + u)) t -
        if a ≤ t then S.foldr mul1Minus (fun u => f (s + u)) (t - a) else 0) =
      (S.foldr mul1Minus f (s + t) -
        if a ≤ s + t then S.foldr mul1Minus f (s + t - a) else 0)
    have h1 : a ≤ t := by omega
    have h2 : a ≤ s + t := by omega
    simp only [h1, h2, ↓reduceIte]
    rw [foldr_mul1Minus_shift S s f (by omega),
      foldr_mul1Minus_shift S s f (by omega),
      show s + (t - a) = s + t - a by omega]

private lemma foldr_div1Minus_mul1Minus : ∀ (S : List Nat) (f : FPS),
    (∀ a ∈ S, 1 ≤ a) → S.foldr div1Minus (S.foldr mul1Minus f) = f
  | [], _, _ => rfl
  | a :: S, f, hall => by
    simp only [List.foldr_cons]
    have ha : 1 ≤ a := hall a (by simp)
    have hcomm : ∀ (T : List Nat) (g : FPS),
        div1Minus a (T.foldr div1Minus g) = T.foldr div1Minus (div1Minus a g) := by
      intro T g; induction T with
      | nil => rfl
      | cons b U ih => simp only [List.foldr_cons, ← ih, div1Minus_comm]
    rw [hcomm S, div1Minus_mul1Minus ha,
      foldr_div1Minus_mul1Minus S f (fun b hb => hall b (List.mem_cons_of_mem a hb))]

/-- Check every block difference `0..p` of `hSlice` (length `K * (p + 1)`). -/
def checkBlockDiffs (p : Nat) (minW : Int) (blocks : List (List Int)) : Bool :=
  match blocks with
  | [] => false
  | b0 :: _ =>
    if !b0.all (fun x => decide (0 ≤ x + minW)) then false
    else
      let rec go : Nat → List (List Int) → Bool
        | 0, _ => true
        | m + 1, cur =>
          let nxt := blockDiffStep cur
          match nxt with
          | [] => false
          | c0 :: _ =>
            if c0.all (fun x => decide (0 ≤ x)) then go m nxt
            else false
      go p blocks

private lemma checkBlockDiffs_go_spec (K : Nat) :
    ∀ (m d : Nat) (f : FPS) (n0 : Nat) (cur : List (List Int)),
      m + 1 ≤ cur.length →
      (∀ j < cur.length, (cur.getD j []).length = K) →
      (∀ j < cur.length, ∀ r < K, (cur.getD j []).getD r 0 = diffKIter K d f (n0 + K * j + r)) →
      checkBlockDiffs.go m cur = true →
      ∀ t, 1 ≤ t → t ≤ m → ∀ r < K, 0 ≤ diffKIter K (d + t) f (n0 + r)
  | 0, _, _, _, _, _, _, _, _, _, ht1, ht2, _, _ => by omega
  | m + 1, d, f, n0, cur, hlen, hblen, hget, hgo, t, ht1, ht2, r, hr => by
    unfold checkBlockDiffs.go at hgo
    set nxt := blockDiffStep cur
    have hnxt_len : nxt.length = cur.length - 1 := blockDiffStep_length cur
    cases hnxt : nxt with
    | nil => rw [hnxt] at hgo; simp at hgo
    | cons c0 cs =>
      rw [hnxt] at hgo
      dsimp only at hgo
      split_ifs at hgo with hc0
      · have hc0_len : c0.length = K := by
          have : c0 = nxt.getD 0 [] := by rw [hnxt]; rfl
          rw [this]
          cases hcur : cur with
          | nil => rw [hcur] at hlen; simp at hlen
          | cons b0 rest =>
            cases rest with
            | nil => rw [hcur] at hlen; simp at hlen
            | cons b1 rest2 =>
              have h0 := hblen 0 (by rw [hcur]; simp)
              have h1 := hblen 1 (by rw [hcur]; simp)
              rw [hcur] at h0 h1
              simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1
              simp only [nxt, hcur, blockDiffStep, List.getD_cons_zero, subList_length, h0, h1,
                Nat.max_self]
        have hc0_all : ∀ r' < K, 0 ≤ c0.getD r' 0 := fun r' hr' => by
          rw [getD_eq_getElem_int (by omega)]
          have hmem := List.getElem_mem (by omega : r' < c0.length)
          simpa using List.all_eq_true.mp hc0 c0[r'] hmem
        have hnxt_get : ∀ j < nxt.length, ∀ r' < K,
            (nxt.getD j []).getD r' 0 = diffKIter K (d + 1) f (n0 + K * j + r') := by
          intro j hj r' hr'
          rw [getD_blockDiffStep cur j r' (by omega), hget (j + 1) (by omega) r' hr',
            hget j (by omega) r' hr']
          simp only [diffKIter, diffK]
          rw [show n0 + K * (j + 1) + r' = n0 + K * j + r' + K by ring]
        by_cases ht_eq : t = 1
        · subst ht_eq
          have h0 := hc0_all r hr
          have h1 := hnxt_get 0 (by omega) r hr
          rw [hnxt] at h1
          simp only [List.getD_cons_zero, Nat.mul_zero, Nat.add_zero] at h1
          rw [← h1]; exact h0
        · have hnxt_blen : ∀ j < nxt.length, (nxt.getD j []).length = K := by
            intro j hj
            have hstep : ∀ (bs : List (List Int)) (j : Nat),
                j + 1 < bs.length → (∀ i < bs.length, (bs.getD i []).length = K) →
                ((blockDiffStep bs).getD j []).length = K := by
              intro bs; induction bs with
              | nil => intro _ h; simp at h
              | cons b0 rest ih =>
                cases rest with
                | nil => intro _ h; simp at h
                | cons b1 rest2 =>
                  intro j hj hall
                  cases j with
                  | zero =>
                    simp only [blockDiffStep, List.getD_cons_zero, subList_length]
                    have h0 := hall 0 (by simp)
                    have h1 := hall 1 (by simp)
                    simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1
                    omega
                  | succ j =>
                    simp only [blockDiffStep, List.getD_cons_succ]
                    exact ih j (by simp at hj ⊢; omega) (fun i hi => by
                      simpa using hall (i + 1) (by simp at hi ⊢; omega))
            exact hstep cur j (by omega) hblen
          have hrec := checkBlockDiffs_go_spec K m (d + 1) f n0 (c0 :: cs)
            (by rw [← hnxt]; omega) (by rw [← hnxt]; exact hnxt_blen)
            (by rw [← hnxt]; exact hnxt_get) hgo (t - 1) (by omega) (by omega) r hr
          rwa [show d + 1 + (t - 1) = d + t by omega] at hrec

/-- Build `wSlice` of length `L` by summing `repeatToLen L (rotateLeft Zb w_E)` across `w_int`. -/
def evalWSlice (w_int : List (Nat × List Int)) (Zb L : Nat) : List Int :=
  w_int.foldl (fun acc p => addList acc (repeatToLen L (rotateLeft Zb p.2))) (List.replicate L 0)

lemma evalWSlice_spec (w_int : List (Nat × List Int)) (Zb L : Nat)
    (hne : ∀ p ∈ w_int, p.2 ≠ []) :
    PrefixEq L (evalWSlice w_int Zb L)
      (fun t => (w_int.map (fun p => periodicFPS p.2 (Zb + t))).sum) := by
  have hfold : ∀ (ws : List (Nat × List Int)) (acc : List Int) (f : FPS),
      (∀ p ∈ ws, p.2 ≠ []) → PrefixEq L acc f →
      PrefixEq L (ws.foldl (fun a p => addList a (repeatToLen L (rotateLeft Zb p.2))) acc)
        (fun t => f t + (ws.map (fun p => periodicFPS p.2 (Zb + t))).sum) := by
    intro ws
    induction ws with
    | nil => intro acc f _ hacc; simpa using hacc
    | cons p rest ih =>
      intro acc f hall hacc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hp_ne : p.2 ≠ [] := hall p (by simp)
      have hrot_ne : rotateLeft Zb p.2 ≠ [] := by
        intro h; have := rotateLeft_length Zb p.2; rw [h] at this
        exact hp_ne (List.eq_nil_of_length_eq_zero this.symm)
      have hterm : PrefixEq L (repeatToLen L (rotateLeft Zb p.2)) (fun t => periodicFPS p.2 (Zb + t)) := by
        refine ⟨repeatToLen_length L _, fun t ht => ?_⟩
        dsimp only
        rw [getD_repeatToLen hrot_ne L ht, rotateLeft_length,
          getD_rotateLeft hp_ne (Nat.mod_lt t (List.length_pos_of_ne_nil hp_ne)),
          periodicFPS_eq hp_ne]
        congr 1
        simp [Nat.add_mod, Nat.add_comm]
      have hacc' := prefixEq_addList hacc hterm
      have hres := ih _ _ (fun q hq => hall q (List.mem_cons_of_mem p hq)) hacc'
      refine ⟨hres.1, fun t ht => ?_⟩
      rw [hres.2 t ht]; dsimp only; unfold addFPS; ring
  have hinit : PrefixEq L (List.replicate L 0) zeroFPS :=
    ⟨List.length_replicate, fun t ht => by
      rw [getD_eq_getElem_int (by simp; omega), List.getElem_replicate]; rfl⟩
  have h := hfold w_int (List.replicate L 0) zeroFPS hne hinit
  unfold evalWSlice
  refine ⟨h.1, fun t ht => ?_⟩
  rw [h.2 t ht]; simp [zeroFPS]

/-- Check every pair `(E, num_E)` against `(E', w_E)` for periodic splitting, length, `minW`, and `Q_per`. -/
def checkSplittingAux (base : List Nat) (K J : Nat) (D_scale : Int) :
    List (Nat × List Int) → List (Nat × List Int) → Int → List Int → Option (Int × List Int)
  | [], [], accMin, accQ => some (accMin, accQ)
  | (E, numE) :: ns, (Ew, wE) :: ws, accMin, accQ =>
    if E != Ew || numE.length > J || wE.length != 2 * E || wE.isEmpty then none
    else
      let piE := periodFold (2 * E) numE
      let d0w := base.foldr cycMul1Minus wE
      let rem := subList (scaleList D_scale piE) d0w
      if checkPeriodicK K rem then
        checkSplittingAux base K J D_scale ns ws (accMin + listMin wE) (addList accQ (repeatToLen K rem))
      else none
  | _, _, _, _ => none

/-- Iterate monotone-chain checks over `initParts` (all elements of `parts` except the last). -/
def runInitParts : List Nat → List Int → Nat → Option (List Int × Nat)
  | [], cur, Z => some (cur, Z)
  | a :: rest, cur, Z =>
    let nxt := div1MinusList a cur
    match findWindow nxt a Z 0 with
    | none => none
    | some W =>
      let Z' := lastNegPlusOne (nxt.take W)
      runInitParts rest nxt Z'

/-- Scan `xs` (representing `F[0..Dlim]`) to check all neg indices are odd, find `minNeg`, and sum `-F r`. -/
def scanFPrefix : Nat → List Int → Bool × Nat × Int
  | _, [] => (true, 0, 0)
  | idx, x :: xs =>
    let (okRest, minRest, sumRest) := scanFPrefix (idx + 1) xs
    if x < 0 then
      let okHere := idx % 2 == 1
      let minHere := if sumRest == 0 then idx else min idx minRest
      (okHere && okRest, minHere, sumRest + (-x))
    else
      (okRest, minRest, sumRest)

/-- Check every even offset `0, 2, 4, ...` in a slice is `≥ A`. -/
def checkEvenOffsetsGe (A : Int) : List Int → Bool
  | [] => true
  | [x] => decide (A ≤ x)
  | x :: _ :: rest => decide (A ≤ x) && checkEvenOffsetsGe A rest

/-- Check exact `D[0..Dlim]` signs against the claimed failure band. -/
def checkDPrefix (k cm : Nat) : Nat → List Int → Bool
  | _, [] => true
  | n, x :: xs =>
    let okHere :=
      if n == k + 1 then true
      else if k + 3 ≤ n && n ≤ k + cm && (n - k) % 2 == 1 then decide (x < 0)
      else decide (0 ≤ x)
    okHere && checkDPrefix k cm (n + 1) xs

/-- Split a nonempty list into `(init, last)`. -/
def splitLast : List Nat → Option (List Nat × Nat)
  | [] => none
  | [x] => some ([], x)
  | x :: xs =>
    match splitLast xs with
    | none => none
    | some (init, last) => some (x :: init, last)

/-- Check `xs.Nodup` in pure `Bool`. -/
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(x ∈ xs) && nodupB xs

/-- **Complete pure-boolean certificate verifier** (`0` floats, `0` rationals, `0` random indexing). -/
def checkBandCert (c : BandCert) : Bool :=
  if !(2 ≤ c.k && c.k % 2 == 0 && 3 ≤ c.u && c.u % 2 == 1 && 1 ≤ c.K && 0 < c.D_scale && 0 ≤ c.A) then false
  else if !(nodupB c.base && c.base.all (fun a => a % 2 == 1 && decide (a < c.u) && c.K % a == 0)) then false
  else
    let nums := marginNumsList c.k
    match checkSplittingAux c.base c.K c.J c.D_scale nums c.w_int 0 (List.replicate c.K 0) with
    | none => false
    | some (sumMin, Q_per) =>
      if !(c.minW ≤ sumMin) then false
      else
        let degD := c.base.sum
        let ns := max c.J degD
        let p := c.base.length
        let Zb := ns + c.K * c.j0
        let parts := (oddLtList c.u).filter (fun a => !(a ∈ c.base))
        match splitLast parts with
        | none => false
        | some (initParts, lastA) =>
          let Lparts := max Zb (max (c.WA + lastA) (c.Dlim + 1))
          let R_short := evalMarginRatio nums Lparts
          let G_short := c.base.foldr div1MinusList R_short
          let s := ns - degD
          let G_init := (G_short.drop s).take degD
          let W_init := evalWSlice c.w_int s degD
          let H_init := subList (scaleList c.D_scale G_init) W_init
          let P_init := c.base.foldr mul1MinusList H_init
          let tailLen := c.K * (c.j0 + p + 1)
          let P_tail := repeatToLen tailLen (rotateLeft ns Q_per)
          let P_sh := P_init ++ P_tail
          let H_sh_all := c.base.foldr div1MinusList P_sh
          let hSlice := H_sh_all.drop (degD + c.K * c.j0)
          let blocks := takeBlocks c.K (p + 1) hSlice
          if !checkBlockDiffs p c.minW blocks then false
          else
            let Z0 := lastNegPlusOne (G_short.take Zb)
            match runInitParts initParts G_short Z0 with
            | none => false
            | some (prevList, Zprev) =>
              let F_list := div1MinusList lastA prevList
              if !(Zprev ≤ c.WA && c.TA ≤ c.WA && c.WA + lastA ≤ F_list.length && c.Dlim + 1 ≤ c.TA) then false
              else if !((F_list.drop c.WA).take lastA).all (fun x => decide (c.A ≤ x)) then false
              else if !((F_list.drop c.TA).take (c.WA - c.TA)).all (fun x => decide (c.A ≤ x)) then false
              else if !((F_list.drop (c.Dlim + 1)).take (c.TA - (c.Dlim + 1))).all (fun x => decide (0 ≤ x)) then false
              else
                let fPref := F_list.take (c.Dlim + 1)
                let (okOdd, minNeg, sumNeg) := scanFPrefix 0 fPref
                if !(okOdd && sumNeg ≤ c.A) then false
                else
                  let okTrans :=
                    if sumNeg == 0 then true
                    else if minNeg + c.u < c.TA then
                      checkEvenOffsetsGe c.A ((F_list.drop (minNeg + c.u)).take (c.TA - (minNeg + c.u)))
                    else true
                  if !okTrans then false
                  else
                    let cm := cmax c.k
                    if !(cm < 3 || c.k + cm ≤ c.Dlim) then false
                    else
                      let tailOdds := oddRange c.u c.Dlim
                      let D_list := tailOdds.foldr div1MinusList fPref
                      checkDPrefix c.k cm 0 D_list

/-! ## Section 6: Helper soundness lemmas for `checkBandCert` -/

private lemma nodup_of_nodupB : ∀ {xs : List Nat}, nodupB xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodup_of_nodupB h.2⟩

private lemma splitLast_spec : ∀ {xs init : List Nat} {last : Nat},
    splitLast xs = some (init, last) → xs = init ++ [last]
  | [], _, _, h => by simp [splitLast] at h
  | [x], init, last, h => by
    simp only [splitLast, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | x :: y :: rest, init, last, h => by
    unfold splitLast at h
    cases hs : splitLast (y :: rest) with
    | none => rw [hs] at h; simp at h
    | some p =>
      rcases p with ⟨i', l'⟩
      rw [hs] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hrec := splitLast_spec hs
      simp [hrec]

private lemma checkSplittingAux_spec (base : List Nat) (K J : Nat) (hK : 1 ≤ K) (D_scale : Int) :
    ∀ (ns ws : List (Nat × List Int)) (acc sumMin : Int) (accQ Q_per : List Int),
      accQ.length = K →
      checkSplittingAux base K J D_scale ns ws acc accQ = some (sumMin, Q_per) →
      ns.length = ws.length ∧
      (∀ p ∈ ns, 1 ≤ p.1 → p.2.length ≤ J) ∧
      (∀ p ∈ ws, p.2 ≠ []) ∧
      Q_per.length = K ∧
      (∀ n : Nat, (∀ p ∈ ns, 1 ≤ p.1) → max J base.sum ≤ n →
        periodicFPS Q_per n = periodicFPS accQ n +
          ((ns.map (fun p => D_scale * div1Minus (2 * p.1) (polyFPS p.2) n)).sum -
           (ws.map (fun q => base.foldr mul1Minus (periodicFPS q.2) n)).sum)) ∧
      (∀ n : Nat, sumMin - acc ≤ (ws.map (fun q => periodicFPS q.2 n)).sum)
  | [], [], acc, sumMin, accQ, Q_per, haccQ, h => by
    simp only [checkSplittingAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨rfl, fun _ hp => by simp at hp, fun _ hp => by simp at hp, haccQ, ?_, ?_⟩
    · intro n _ _; simp
    · intro n; simp
  | [], _ :: _, _, _, _, _, _, h => by simp [checkSplittingAux] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [checkSplittingAux] at h
  | (E, numE) :: ns, (Ew, wE) :: ws, acc, sumMin, accQ, Q_per, haccQ, h => by
    unfold checkSplittingAux at h
    by_cases hbad : (E != Ew || decide (numE.length > J) || wE.length != 2 * E || wE.isEmpty) = true
    · simp only [hbad, ↓reduceIte] at h; cases h
    · simp only [hbad, ↓reduceIte] at h
      by_cases hper : checkPeriodicK K (subList (scaleList D_scale (periodFold (2 * E) numE)) (base.foldr cycMul1Minus wE)) = true
      · simp only [hper, ↓reduceIte] at h
        simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, gt_iff_lt, not_or, not_not] at hbad
        rcases hbad with ⟨⟨⟨hEEw, hlenJ⟩, hwlen⟩, hwne_b⟩
        subst hEEw
        have hwne : wE ≠ [] := by cases wE <;> simp_all
        set rem := subList (scaleList D_scale (periodFold (2 * E) numE)) (base.foldr cycMul1Minus wE)
        have haccQ' : (addList accQ (repeatToLen K rem)).length = K := by
          rw [addList_length, haccQ, repeatToLen_length, Nat.max_self]
        have hrec := checkSplittingAux_spec base K J hK D_scale ns ws (acc + listMin wE) sumMin
          (addList accQ (repeatToLen K rem)) Q_per haccQ' h
        refine ⟨by simp [hrec.1], ?_, ?_, hrec.2.2.2.1, ?_, ?_⟩
        · intro p hp hp1
          rcases List.mem_cons.mp hp with rfl | hp'
          · dsimp only; omega
          · exact hrec.2.1 p hp' hp1
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hwne
          · exact hrec.2.2.1 q hq'
        · intro n hall hn
          have hE1 : 1 ≤ E := hall (E, numE) (by simp)
          have hper2 : 1 ≤ 2 * E := by omega
          have hrem_len : rem.length = 2 * E := by
            have h1 := periodFold_length hper2 numE
            have h2 : (base.foldr cycMul1Minus wE).length = wE.length := by
              clear * -
              induction base with
              | nil => rfl
              | cons a T ih => simp only [List.foldr_cons, cycMul1Minus_length, ih]
            rw [subList_length, scaleList_length, h1, h2, hwlen, Nat.max_self]
          have hrem_ne : rem ≠ [] := by
            intro hem; rw [hem] at hrem_len; simp at hrem_len; omega
          have hrem_eq : D_scale * div1Minus (2 * E) (polyFPS numE) n -
              base.foldr mul1Minus (periodicFPS wE) n = periodicFPS rem n := by
            rw [div1Minus_polyFPS_eq_periodic hper2 numE (by omega),
              foldr_mul1Minus_periodicFPS base hwne (by omega)]
            have hpf_ne : periodFold (2 * E) numE ≠ [] := by
              intro hem; have := periodFold_length hper2 numE; rw [hem] at this; simp at this; omega
            have hd0_len : (base.foldr cycMul1Minus wE).length = 2 * E := by
              clear * - hwlen
              induction base with
              | nil => exact hwlen
              | cons a T ih => simp only [List.foldr_cons, cycMul1Minus_length, ih]
            have hd0_ne : base.foldr cycMul1Minus wE ≠ [] := by
              intro hem; rw [hem] at hd0_len; simp at hd0_len; omega
            rw [periodicFPS_eq hpf_ne, periodicFPS_eq hd0_ne, periodicFPS_eq hrem_ne,
              periodFold_length hper2 numE, hd0_len, hrem_len]
            have hs := congrFun (polyFPS_subList (scaleList D_scale (periodFold (2 * E) numE))
              (base.foldr cycMul1Minus wE)) (n % (2 * E))
            have hsc := congrFun (polyFPS_scaleList D_scale (periodFold (2 * E) numE)) (n % (2 * E))
            unfold polyFPS subFPS at hs
            unfold polyFPS scaleFPS at hsc
            dsimp only at hs hsc
            rw [hs, hsc]
          have hrec_q := hrec.2.2.2.2.1 n (fun p hp => hall p (List.mem_cons_of_mem _ hp)) hn
          rw [periodicFPS_addList_eq hK haccQ (repeatToLen_length K rem),
            periodicFPS_repeatToLen_K hK hrem_ne hper] at hrec_q
          simp only [List.map_cons, List.sum_cons]
          linarith
        · intro n
          simp only [List.map_cons, List.sum_cons]
          have hmin_le : listMin wE ≤ periodicFPS wE n := by
            rw [periodicFPS_eq hwne]
            exact listMin_le_getD hwne (Nat.mod_lt n (List.length_pos_of_ne_nil hwne))
          have hrest := hrec.2.2.2.2.2 n
          linarith
      · simp only [hper, ↓reduceIte] at h; cases h

private lemma runInitParts_spec (L : Nat) :
    ∀ (ps : List Nat) (cur res : List Int) (Z Zout : Nat) (f : FPS),
      (∀ a ∈ ps, 1 ≤ a) →
      PrefixEq L cur f →
      Z ≤ L →
      (∀ n, Z ≤ n → 0 ≤ f n) →
      runInitParts ps cur Z = some (res, Zout) →
      PrefixEq L res (ps.foldl (fun g a => div1Minus a g) f) ∧
        Zout ≤ L ∧
        ∀ n, Zout ≤ n → 0 ≤ (ps.foldl (fun g a => div1Minus a g) f) n
  | [], cur, res, Z, Zout, f, _, hcur, hZL, hf, h => by
    simp only [runInitParts, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hcur, hZL, hf⟩
  | a :: rest, cur, res, Z, Zout, f, hall, hcur, hZL, hf, h => by
    unfold runInitParts at h
    dsimp only at h
    have ha : 1 ≤ a := hall a (by simp)
    have hnxt : PrefixEq L (div1MinusList a cur) (div1Minus a f) := prefixEq_div1MinusList ha hcur
    cases hw : findWindow (div1MinusList a cur) a Z 0 with
    | none => rw [hw] at h; cases h
    | some W =>
      rw [hw] at h
      dsimp only at h
      rcases findWindow_spec ha (by rw [hnxt.1]; exact hZL) hw with ⟨hZW, hWa, hwin⟩
      have hgeW : ∀ n, W ≤ n → 0 ≤ div1Minus a f n :=
        div1Minus_ge_of_window ha hf hZW (fun n hn1 hn2 => by
          have := hwin n hn1 hn2
          rw [hnxt.2 n (by rw [hnxt.1] at hWa; omega)] at this
          exact this)
      have hWL : W ≤ L := by rw [hnxt.1] at hWa; omega
      have htk := lastNegPlusOne_spec ((div1MinusList a cur).take W)
      set Z' := lastNegPlusOne ((div1MinusList a cur).take W)
      have htk_len : ((div1MinusList a cur).take W).length = W := by
        rw [List.length_take, hnxt.1]; omega
      have hZ'W : Z' ≤ W := by rw [htk_len] at htk; exact htk.1
      have hgeZ' : ∀ n, Z' ≤ n → 0 ≤ div1Minus a f n := by
        intro n hn
        by_cases hlt : n < W
        · have h1 := htk.2 n hn (by omega)
          have htk_eq := (prefixEq_take hnxt hWL).2 n hlt
          rw [htk_eq] at h1
          exact h1
        · exact hgeW n (by omega)
      simp only [List.foldl_cons]
      exact runInitParts_spec L rest (div1MinusList a cur) res Z' Zout (div1Minus a f)
        (fun b hb => hall b (List.mem_cons_of_mem a hb)) hnxt (by omega) hgeZ' h

private lemma foldl_div1Minus_eq_foldr : ∀ (S : List Nat) (f : FPS),
    S.foldl (fun g a => div1Minus a g) f = S.foldr div1Minus f
  | [], _ => rfl
  | a :: S, f => by
    simp only [List.foldl_cons, List.foldr_cons, foldl_div1Minus_eq_foldr S]
    clear * -
    induction S with
    | nil => rfl
    | cons b T ih =>
      simp only [List.foldr_cons]
      rw [ih, div1Minus_comm]

private lemma scanFPrefix_spec (xs0 : List Int) :
    ∀ (idx : Nat) (xs : List Int),
      xs = xs0.drop idx → idx ≤ xs0.length →
      let (okOdd, minNeg, sumNeg) := scanFPrefix idx xs
      (okOdd = true → ∀ r, idx ≤ r → r < xs0.length → xs0.getD r 0 < 0 → r % 2 = 1) ∧
      (sumNeg = ∑ r ∈ ((Finset.range xs0.length).filter (fun r => idx ≤ r ∧ xs0.getD r 0 < 0)),
        -xs0.getD r 0) ∧
      (0 < sumNeg → ∀ r, idx ≤ r → r < xs0.length → xs0.getD r 0 < 0 → minNeg ≤ r)
  | idx, [], hxs, hidx => by
    have hEq : idx = xs0.length := by
      have := congrArg List.length hxs; simp at this; omega
    subst hEq
    unfold scanFPrefix
    dsimp only
    refine ⟨fun _ r h1 h2 => by omega, ?_, fun h => by omega⟩
    symm
    refine Finset.sum_eq_zero fun r hr => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hr; omega
  | idx, x :: xs, hxs, hidx => by
    have hidx_lt : idx < xs0.length := by
      by_contra hge
      have : xs0.drop idx = [] := List.drop_eq_nil_of_le (by omega)
      rw [this] at hxs; cases hxs
    have hx_eq : x = xs0.getD idx 0 := by
      have hd := List.drop_eq_getElem_cons hidx_lt
      rw [hd] at hxs
      rw [getD_eq_getElem_int hidx_lt, (List.cons.inj hxs).1]
    have hxs_eq : xs = xs0.drop (idx + 1) := by
      have hd := List.drop_eq_getElem_cons hidx_lt
      rw [hd] at hxs; exact (List.cons.inj hxs).2
    have hrec := scanFPrefix_spec xs0 (idx + 1) xs hxs_eq (by omega)
    rcases hsc : scanFPrefix (idx + 1) xs with ⟨okR, minR, sumR⟩
    rw [hsc] at hrec
    dsimp only at hrec
    rcases hrec with ⟨hoddR, hsumR, hminR⟩
    have hsumR_nn : 0 ≤ sumR := by
      rw [hsumR]
      refine Finset.sum_nonneg fun r hr => ?_
      simp only [Finset.mem_filter] at hr; linarith
    have hset : (Finset.range xs0.length).filter (fun r => idx ≤ r ∧ xs0.getD r 0 < 0) =
        (if xs0.getD idx 0 < 0 then {idx} else ∅) ∪
        (Finset.range xs0.length).filter (fun r => idx + 1 ≤ r ∧ xs0.getD r 0 < 0) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
      split_ifs with hlt
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2, h3⟩
          by_cases hr : r = idx
          · exact Or.inl hr
          · exact Or.inr ⟨h1, by omega, h3⟩
        · rintro (rfl | ⟨h1, h2, h3⟩)
          · exact ⟨hidx_lt, le_refl _, hlt⟩
          · exact ⟨h1, by omega, h3⟩
      · simp only [Finset.notMem_empty, false_or]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, ?_, h3⟩
          by_cases hr : r = idx
          · subst hr; exact absurd h3 hlt
          · omega
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
    unfold scanFPrefix
    rw [hsc]
    dsimp only
    by_cases hlt : x < 0
    · simp only [hlt, ↓reduceIte]
      have hlt' : xs0.getD idx 0 < 0 := by rw [← hx_eq]; exact hlt
      simp only [hlt', ↓reduceIte] at hset
      have hnotmem : idx ∉ (Finset.range xs0.length).filter (fun r => idx + 1 ≤ r ∧ xs0.getD r 0 < 0) := by
        simp only [Finset.mem_filter, Finset.mem_range]; omega
      refine ⟨?_, ?_, ?_⟩
      · intro hok r hr1 hr2 hrneg
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        by_cases hri : r = idx
        · subst hri; exact hok.1
        · exact hoddR hok.2 r (by omega) hr2 hrneg
      · rw [hset, Finset.singleton_union, Finset.sum_insert hnotmem, ← hsumR, ← hx_eq]
        ring
      · intro _ r hr1 hr2 hrneg
        by_cases hsr : (sumR == 0) = true
        · simp only [hsr, ↓reduceIte]
          have hsr0 : sumR = 0 := eq_of_beq hsr
          by_cases hri : r = idx
          · omega
          · exfalso
            have hmem : r ∈ (Finset.range xs0.length).filter (fun r => idx + 1 ≤ r ∧ xs0.getD r 0 < 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr2, by omega, hrneg⟩
            have hpos : 0 < -xs0.getD r 0 := by linarith
            have hle := Finset.single_le_sum (f := fun t => -xs0.getD t 0)
              (fun t ht => by simp only [Finset.mem_filter] at ht; linarith) hmem
            linarith
        · simp only [hsr, ↓reduceIte]
          have hsr_pos : 0 < sumR := by
            have hne : sumR ≠ 0 := fun e => hsr (beq_iff_eq.mpr e)
            omega
          by_cases hri : r = idx
          · subst hri; exact min_le_left _ _
          · exact le_trans (min_le_right _ _) (hminR hsr_pos r (by omega) hr2 hrneg)
    · simp only [hlt, ↓reduceIte]
      have hlt' : ¬ xs0.getD idx 0 < 0 := by rw [← hx_eq]; exact hlt
      simp only [hlt', ↓reduceIte, Finset.empty_union] at hset
      refine ⟨?_, ?_, ?_⟩
      · intro hok r hr1 hr2 hrneg
        by_cases hri : r = idx
        · subst hri; exact absurd hrneg hlt'
        · exact hoddR hok r (by omega) hr2 hrneg
      · rw [hset, hsumR]
      · intro hpos r hr1 hr2 hrneg
        by_cases hri : r = idx
        · subst hri; exact absurd hrneg hlt'
        · exact hminR hpos r (by omega) hr2 hrneg

private lemma checkEvenOffsetsGe_spec (A : Int) :
    ∀ (xs : List Int), checkEvenOffsetsGe A xs = true →
      ∀ i < xs.length, i % 2 = 0 → A ≤ xs.getD i 0
  | [], _, i, hi, _ => by simp at hi
  | [x], h, i, hi, _ => by
    simp only [checkEvenOffsetsGe, decide_eq_true_eq] at h
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simpa using h
  | x :: y :: rest, h, i, hi, hpar => by
    simp only [checkEvenOffsetsGe, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      cases i with
      | zero => omega
      | succ i =>
        simp only [List.getD_cons_succ]
        exact checkEvenOffsetsGe_spec A rest h.2 i (by simp at hi; omega) (by omega)

private lemma checkDPrefix_spec (k cm : Nat) (xs0 : List Int) :
    ∀ (idx : Nat) (xs : List Int),
      xs = xs0.drop idx → idx ≤ xs0.length →
      checkDPrefix k cm idx xs = true →
      ∀ n, idx ≤ n → n < xs0.length → n ≠ k + 1 →
        (xs0.getD n 0 < 0 ↔ k + 3 ≤ n ∧ n ≤ k + cm ∧ (n - k) % 2 = 1)
  | idx, [], hxs, hidx, _, n, hn1, hn2, _ => by
    have hEq : idx = xs0.length := by
      have := congrArg List.length hxs; simp at this; omega
    omega
  | idx, x :: xs, hxs, hidx, hck, n, hn1, hn2, hne => by
    have hidx_lt : idx < xs0.length := by
      by_contra hge
      have : xs0.drop idx = [] := List.drop_eq_nil_of_le (by omega)
      rw [this] at hxs; cases hxs
    have hx_eq : x = xs0.getD idx 0 := by
      have hd := List.drop_eq_getElem_cons hidx_lt
      rw [hd] at hxs
      rw [getD_eq_getElem_int hidx_lt, (List.cons.inj hxs).1]
    have hxs_eq : xs = xs0.drop (idx + 1) := by
      have hd := List.drop_eq_getElem_cons hidx_lt
      rw [hd] at hxs; exact (List.cons.inj hxs).2
    unfold checkDPrefix at hck
    simp only [Bool.and_eq_true] at hck
    by_cases hni : n = idx
    · subst hni
      have h1 := hck.1
      rw [← hx_eq]
      have hne_b : (n == k + 1) = false := beq_false_of_ne hne
      simp only [hne_b, Bool.false_eq_true, ↓reduceIte] at h1
      split_ifs at h1 with hband
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hband h1
        exact ⟨fun _ => ⟨hband.1.1, hband.1.2, hband.2⟩, fun _ => h1⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hband h1
        exact ⟨fun hlt => by omega, fun hb => absurd ⟨⟨hb.1, hb.2.1⟩, hb.2.2⟩ hband⟩
    · exact checkDPrefix_spec k cm xs0 (idx + 1) xs hxs_eq (by omega) hck.2 n (by omega) hn2 hne

/-! ## Section 7: Headline soundness theorem `bands_of_checkBandCert` -/

private lemma of_if_not_false {b c : Bool} (h : (if !b then false else c) = true) :
    b = true ∧ c = true := by
  cases b <;> simp_all

set_option maxHeartbeats 600000 in
/-- **Main certificate soundness theorem**:
if `checkBandCert c = true`, then for every `n ≠ c.k + 1`,
`b c.k n < b (c.k + 1) n ↔ c.k + 3 ≤ n ∧ n ≤ c.k + cmax c.k ∧ (n - c.k) % 2 = 1`. -/
theorem bands_of_checkBandCert (c : BandCert) (hcert : checkBandCert c = true) :
    ∀ n : Nat, n ≠ c.k + 1 →
      (b c.k n < b (c.k + 1) n ↔ c.k + 3 ≤ n ∧ n ≤ c.k + cmax c.k ∧ (n - c.k) % 2 = 1) := by
  unfold checkBandCert at hcert
  -- Unpack Stage 0: basic parameter guards
  rcases of_if_not_false hcert with ⟨hpar, hcert⟩
  rcases of_if_not_false hcert with ⟨hbase, hcert⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpar hbase
  rcases hpar with ⟨⟨⟨⟨⟨⟨hk2, hkeven⟩, hu3⟩, huodd⟩, hK1⟩, hDpos⟩, hAnn⟩
  rcases hbase with ⟨hbase_nd_b, hbase_all⟩
  have hbase_nd : c.base.Nodup := nodup_of_nodupB hbase_nd_b
  have hbase_props : ∀ a ∈ c.base, a % 2 = 1 ∧ a < c.u ∧ a ∣ c.K := fun a ha => by
    have h := List.all_eq_true.mp hbase_all a ha
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, Nat.dvd_of_mod_eq_zero h.2⟩
  -- Unpack Stage 1: periodic splitting
  dsimp only at hcert
  cases hsp : checkSplittingAux c.base c.K c.J c.D_scale (marginNumsList c.k) c.w_int 0 (List.replicate c.K 0) with
  | none => rw [hsp] at hcert; cases hcert
  | some spQ =>
    rcases spQ with ⟨sumMin, Q_per⟩
    rw [hsp] at hcert
    rcases of_if_not_false hcert with ⟨hminW, hcert⟩
    simp only [decide_eq_true_eq] at hminW
    rcases checkSplittingAux_spec c.base c.K c.J hK1 c.D_scale (marginNumsList c.k) c.w_int 0
      sumMin (List.replicate c.K 0) Q_per List.length_replicate hsp with
      ⟨hws_len, hns_len, hws_ne, hQ_len, hsplit_Q, hW_lb⟩
    set degD := c.base.sum
    set ns := max c.J degD
    set p := c.base.length
    set Zb := ns + c.K * c.j0
    set parts := (oddLtList c.u).filter (fun a => !(a ∈ c.base))
    try dsimp only at hcert
    cases hsl : splitLast parts with
    | none => rw [hsl] at hcert; cases hcert
    | some sp =>
      rcases sp with ⟨initParts, lastA⟩
      rw [hsl] at hcert
      have hparts_eq : parts = initParts ++ [lastA] := splitLast_spec hsl
      have hparts_odd : ∀ a ∈ parts, 1 ≤ a ∧ a % 2 = 1 ∧ a < c.u ∧ a ∉ c.base := by
        intro a ha
        simp only [parts, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
          mem_oddLtList huodd] at ha
        exact ⟨by omega, ha.1.1, ha.1.2, ha.2⟩
      have hlastA_pos : 1 ≤ lastA := (hparts_odd lastA (by rw [hparts_eq]; simp)).1
      set Lparts := max Zb (max (c.WA + lastA) (c.Dlim + 1))
      set R_short := evalMarginRatio (marginNumsList c.k) Lparts
      set G_short := c.base.foldr div1MinusList R_short
      set s := ns - degD
      set G_init := (G_short.drop s).take degD
      set W_init := evalWSlice c.w_int s degD
      set H_init := subList (scaleList c.D_scale G_init) W_init
      set P_init := c.base.foldr mul1MinusList H_init
      set tailLen := c.K * (c.j0 + p + 1)
      set P_tail := repeatToLen tailLen (rotateLeft ns Q_per)
      set P_sh := P_init ++ P_tail
      set H_sh_all := c.base.foldr div1MinusList P_sh
      set hSlice := H_sh_all.drop (degD + c.K * c.j0)
      set blocks := takeBlocks c.K (p + 1) hSlice
      set blockLen := c.K * (p + 1)
      rcases of_if_not_false hcert with ⟨hbd_true, hcert⟩
      -- Define exact FPS objects R, G, W, H, H_sh
      set R : FPS := marginRatio c.k
      set G : FPS := c.base.foldr div1Minus R
      set W : FPS := fun n => (c.w_int.map (fun q => periodicFPS q.2 n)).sum
      set H : FPS := fun n => c.D_scale * G n - W n
      set H_sh : FPS := fun u => H (s + u)
      have hbase_pos : ∀ a ∈ c.base, 1 ≤ a := fun a ha => by have := (hbase_props a ha).1; omega
      have hR_pref : PrefixEq Lparts R_short R := prefixEq_evalMarginRatio c.k Lparts
      have hG_pref : PrefixEq Lparts G_short G :=
        prefixEq_foldr_div1MinusList c.base hbase_pos hR_pref
      -- Prove c.base.foldr mul1Minus H n = periodicFPS Q_per n for all n ≥ ns
      have hD0G : c.base.foldr mul1Minus G = R := foldr_mul1Minus_div1Minus c.base R hbase_pos
      have hD0H_eq : ∀ n, c.base.foldr mul1Minus H n =
          (marginNumsList c.k |>.map (fun q => c.D_scale * div1Minus (2 * q.1) (polyFPS q.2) n)).sum -
          (c.w_int.map (fun q => c.base.foldr mul1Minus (periodicFPS q.2) n)).sum := by
        intro n
        have hHdef : H = subFPS (scaleFPS c.D_scale G) W := rfl
        rw [hHdef, foldr_mul1Minus_sub, foldr_mul1Minus_scale, hD0G]
        unfold subFPS scaleFPS
        congr 1
        · unfold R
          rw [marginRatio_eq_sum c.k n, Finset.mul_sum]
          have hlen : (marginNumsList c.k).length = c.k + 1 := marginNumsList_length c.k
          rw [sum_range_eq_list_sum]
          symm
          congr 1
          apply List.ext_getElem (by simp [hlen])
          intro idx hi1 hi2
          simp only [List.getElem_map, List.getElem_range]
          have hidx' : idx < c.k + 1 := by simp [hlen] at hi1; exact hi1
          have hf := marginNumsList_fst hidx'
          have hp := polyFPS_marginNumsList hidx'
          rw [getD_eq_getElem' (by omega)] at hf hp
          rw [hf, hp]
        · have hW_sum : ∀ (ws : List (Nat × List Int)),
              c.base.foldr mul1Minus (fun m => (ws.map (fun q => periodicFPS q.2 m)).sum) n =
              (ws.map (fun q => c.base.foldr mul1Minus (periodicFPS q.2) n)).sum := by
            intro ws
            induction ws with
            | nil =>
              simp only [List.map_nil, List.sum_nil]
              have hz := congrFun (foldr_mul1Minus_finset_sum c.base (∅ : Finset Nat) (fun _ _ => 0)) n
              simpa using hz
            | cons q rest ih =>
              simp only [List.map_cons, List.sum_cons]
              have hadd : (fun m => periodicFPS q.2 m + (rest.map (fun q' => periodicFPS q'.2 m)).sum) =
                  addFPS (periodicFPS q.2) (fun m => (rest.map (fun q' => periodicFPS q'.2 m)).sum) := rfl
              have hfold_add : ∀ (S : List Nat) (f₁ f₂ : FPS),
                  S.foldr mul1Minus (addFPS f₁ f₂) =
                    addFPS (S.foldr mul1Minus f₁) (S.foldr mul1Minus f₂) := by
                intro S f₁ f₂; induction S with
                | nil => rfl
                | cons a T ihT => simp only [List.foldr_cons, ihT, mul1Minus_add]
              rw [hadd, hfold_add]
              unfold addFPS
              rw [ih]
          exact hW_sum c.w_int
      have hns_pos : ∀ q ∈ marginNumsList c.k, 1 ≤ q.1 := fun q hq => by
        rw [List.mem_iff_getElem] at hq
        rcases hq with ⟨idx, hidx, rfl⟩
        have hidx' : idx < c.k + 1 := by rw [marginNumsList_length] at hidx; exact hidx
        have hf := marginNumsList_fst hidx'
        rw [getD_eq_getElem' hidx] at hf; omega
      have hD0H_Q : ∀ n, ns ≤ n → c.base.foldr mul1Minus H n = periodicFPS Q_per n := by
        intro n hn
        have hq := hsplit_Q n hns_pos hn
        rw [periodicFPS_replicate_zero hK1, zero_add] at hq
        rw [hD0H_eq n, hq]
      have hQ_ne : Q_per ≠ [] := by intro h; rw [h] at hQ_len; simp at hQ_len; omega
      have hD0H_per : ∀ n, ns ≤ n → diffK c.K (c.base.foldr mul1Minus H) n = 0 := by
        intro n hn
        unfold diffK
        rw [hD0H_Q (n + c.K) (by omega), hD0H_Q n hn, periodicFPS_eq hQ_ne, periodicFPS_eq hQ_ne,
          hQ_len, Nat.add_mod_right, sub_self]
      have hH_diff_zero : ∀ n, ns ≤ n → diffKIter c.K (p + 1) H n = 0 :=
        diffKIter_foldr_mul1Minus_eq_zero c.base
          (fun a ha => ⟨by have := (hbase_props a ha).1; omega, (hbase_props a ha).2.2⟩)
          hD0H_per
      -- Connect H_sh_all and hSlice to H(Zb + t) via shifted recurrence
      have hdegD_le_ns : degD ≤ ns := le_max_right _ _
      have hs_add : s + degD = ns := Nat.sub_add_cancel hdegD_le_ns
      have hns_le_Lparts : ns ≤ Lparts := by
        have h1 : ns ≤ Zb := by unfold Zb; omega
        have h2 : Zb ≤ Lparts := le_max_left _ _
        omega
      have hG_init_pref : PrefixEq degD G_init (fun u => G (s + u)) := by
        refine ⟨by rw [List.length_take, List.length_drop, hG_pref.1]; omega, fun u hu => ?_⟩
        have hu1 : u < G_init.length := by rw [List.length_take, List.length_drop, hG_pref.1]; omega
        rw [getD_eq_getElem_int hu1, List.getElem_take, List.getElem_drop,
          ← getD_eq_getElem_int (by rw [hG_pref.1]; omega)]
        exact hG_pref.2 (s + u) (by omega)
      have hW_init_pref : PrefixEq degD W_init (fun u => W (s + u)) :=
        evalWSlice_spec c.w_int s degD hws_ne
      have hH_init_pref : PrefixEq degD H_init H_sh := by
        refine ⟨by rw [subList_length, scaleList_length, hG_init_pref.1, hW_init_pref.1, Nat.max_self],
          fun u hu => ?_⟩
        have hsub := congrFun (polyFPS_subList (scaleList c.D_scale G_init) W_init) u
        have hsc := congrFun (polyFPS_scaleList c.D_scale G_init) u
        unfold polyFPS subFPS at hsub
        unfold polyFPS scaleFPS at hsc
        dsimp only at hsub hsc
        rw [hsub, hsc, hG_init_pref.2 u hu, hW_init_pref.2 u hu]
      have hP_init_pref : PrefixEq degD P_init (c.base.foldr mul1Minus H_sh) :=
        prefixEq_foldr_mul1MinusList c.base hbase_pos hH_init_pref
      have hrot_ne : rotateLeft ns Q_per ≠ [] := by
        intro h; have := rotateLeft_length ns Q_per; rw [h] at this
        exact hQ_ne (List.eq_nil_of_length_eq_zero this.symm)
      have hP_tail_len : P_tail.length = tailLen := repeatToLen_length tailLen _
      have hP_tail_get : ∀ u < tailLen, P_tail.getD u 0 = c.base.foldr mul1Minus H_sh (degD + u) := by
        intro u hu
        rw [getD_repeatToLen hrot_ne tailLen hu, rotateLeft_length,
          getD_rotateLeft hQ_ne (Nat.mod_lt u (by omega)), hQ_len]
        rw [foldr_mul1Minus_shift c.base s H (by omega), show s + (degD + u) = ns + u by omega,
          hD0H_Q (ns + u) (by omega), periodicFPS_eq hQ_ne, hQ_len]
        congr 1
        simp [Nat.add_mod, Nat.add_comm]
      have hP_sh_pref : PrefixEq (degD + tailLen) P_sh (c.base.foldr mul1Minus H_sh) := by
        refine ⟨by rw [List.length_append, hP_init_pref.1, hP_tail_len], fun t ht => ?_⟩
        rw [getD_eq_getElem_int (by rw [List.length_append, hP_init_pref.1, hP_tail_len]; exact ht)]
        by_cases htd : t < degD
        · rw [List.getElem_append_left (by rw [hP_init_pref.1]; exact htd),
            ← getD_eq_getElem_int (by rw [hP_init_pref.1]; exact htd)]
          exact hP_init_pref.2 t htd
        · have hge : P_init.length ≤ t := by rw [hP_init_pref.1]; omega
          have hlt_t : t - P_init.length < P_tail.length := by rw [hP_init_pref.1, hP_tail_len]; omega
          rw [List.getElem_append_right hge, ← getD_eq_getElem_int hlt_t, hP_init_pref.1,
            hP_tail_get (t - degD) (by omega), show degD + (t - degD) = t by omega]
      have hH_sh_all_pref : PrefixEq (degD + tailLen) H_sh_all H_sh := by
        have h := prefixEq_foldr_div1MinusList c.base hbase_pos hP_sh_pref
        rwa [foldr_div1Minus_mul1Minus c.base H_sh hbase_pos] at h
      have htail_eq : tailLen = c.K * c.j0 + blockLen := by unfold tailLen blockLen; ring
      have hhSlice_len : hSlice.length = blockLen := by
        rw [List.length_drop, hH_sh_all_pref.1, htail_eq]; omega
      have hhSlice_get : ∀ t < blockLen, hSlice.getD t 0 = H (Zb + t) := by
        intro t ht
        have ht1 : t < hSlice.length := by omega
        rw [getD_eq_getElem_int ht1, List.getElem_drop,
          ← getD_eq_getElem_int (by rw [hH_sh_all_pref.1, htail_eq]; omega),
          hH_sh_all_pref.2 (degD + c.K * c.j0 + t) (by rw [htail_eq]; omega)]
        unfold H_sh Zb
        congr 1; omega
      have hblocks_len : blocks.length = p + 1 := takeBlocks_length c.K (p + 1) hSlice
      have hblocks_blen : ∀ j < blocks.length, (blocks.getD j []).length = c.K := by
        intro j hj
        rw [hblocks_len] at hj
        have hstep : ∀ (m : Nat) (xs : List Int) (j : Nat), j < m → m * c.K ≤ xs.length →
            ((takeBlocks c.K m xs).getD j []).length = c.K := by
          intro m; induction m with
          | zero => intro _ _ hj; omega
          | succ m ih =>
            intro xs j hj hlen
            cases j with
            | zero =>
              simp only [takeBlocks, List.getD_cons_zero, List.length_take]
              have : c.K ≤ (m + 1) * c.K := Nat.le_mul_of_pos_left c.K (Nat.succ_pos m)
              omega
            | succ j =>
              simp only [takeBlocks, List.getD_cons_succ]
              exact ih (xs.drop c.K) j (by omega) (by
                rw [List.length_drop]
                have hmul : (m + 1) * c.K = m * c.K + c.K := by ring
                omega)
        exact hstep (p + 1) hSlice j hj (by rw [hhSlice_len]; unfold blockLen; ring_nf; exact le_refl _)
      have hblocks_get : ∀ j < blocks.length, ∀ r < c.K,
          (blocks.getD j []).getD r 0 = diffKIter c.K 0 H (Zb + c.K * j + r) := by
        intro j hj r hr
        rw [hblocks_len] at hj
        have hlt : j * c.K + r < hSlice.length := by
          rw [hhSlice_len]; unfold blockLen
          have : j * c.K + c.K ≤ (p + 1) * c.K := by
            have : j + 1 ≤ p + 1 := by omega
            have hmul := Nat.mul_le_mul_right c.K this
            simpa [Nat.succ_mul] using hmul
          nlinarith
        rw [getD_takeBlocks c.K (p + 1) hSlice j r hj hr hlt,
          hhSlice_get (j * c.K + r) (by omega)]
        simp only [diffKIter]
        congr 1; ring
      -- Extract Newton hypotheses from checkBlockDiffs
      change checkBlockDiffs p c.minW blocks = true at hbd_true
      unfold checkBlockDiffs at hbd_true
      cases hbl : blocks with
      | nil => rw [hbl] at hblocks_len; simp at hblocks_len
      | cons b0 brest =>
        rw [hbl] at hbd_true
        rcases of_if_not_false hbd_true with ⟨hb0_true, hbd_true⟩
        have hb0_ge : ∀ r < c.K, 0 ≤ H (Zb + r) + c.minW := fun r hr => by
          have hb0_len : b0.length = c.K := by
            have := hblocks_blen 0 (by rw [hblocks_len]; omega)
            rw [hbl] at this; exact this
          have hmem := List.getElem_mem (by omega : r < b0.length)
          have hge : 0 ≤ b0[r] + c.minW := by
            simpa using List.all_eq_true.mp hb0_true b0[r] hmem
          have hget0 := hblocks_get 0 (by rw [hblocks_len]; omega) r hr
          rw [hbl] at hget0
          simp only [List.getD_cons_zero, diffKIter, Nat.mul_zero, Nat.add_zero] at hget0
          rw [getD_eq_getElem_int (by omega)] at hget0
          linarith
        have hdiffs_ge := checkBlockDiffs_go_spec c.K p 0 H Zb (b0 :: brest)
          (by rw [← hbl, hblocks_len]) (by rw [← hbl]; exact hblocks_blen)
          (by rw [← hbl]; exact hblocks_get) hbd_true
        -- Conclude G n ≥ 0 for ALL n ≥ Zb!
        have hG_ge_Zb : ∀ n, Zb ≤ n → 0 ≤ G n := by
          intro n hn
          set r := (n - Zb) % c.K
          set j := (n - Zb) / c.K
          have hr : r < c.K := Nat.mod_lt _ (by omega)
          have hn_eq : n = Zb + r + c.K * j := by
            have := Nat.div_add_mod (n - Zb) c.K
            dsimp only [r, j]; omega
          have hnewt : H (Zb + r + c.K * 0) ≤ H (Zb + r + c.K * j) := by
            refine newton_ge_zero_val p (fun t => H (Zb + r + c.K * t)) ?_ ?_ j
            · intro t
              rw [diff1Iter_eq_diffKIter]
              exact hH_diff_zero (Zb + r + c.K * t) (by unfold Zb; omega)
            · intro m hm1 hm2
              rw [diff1Iter_eq_diffKIter, Nat.mul_zero, Nat.add_zero]
              simpa using hdiffs_ge m hm1 hm2 r hr
          simp only [Nat.mul_zero, Nat.add_zero] at hnewt
          have hH_lb : -c.minW ≤ H n := by
            rw [hn_eq]; have := hb0_ge r hr; linarith
          have hW_n : c.minW ≤ W n := by
            have h1 := hW_lb n
            linarith
          have hDG : 0 ≤ c.D_scale * G n := by
            unfold H at hH_lb; linarith
          nlinarith
        -- Unpack Stage 2: parts loop (initParts ++ [lastA])
        have hZb_le_Lparts : Zb ≤ Lparts := le_max_left _ _
        set Z0 := lastNegPlusOne (G_short.take Zb)
        have hZ0_spec := lastNegPlusOne_spec (G_short.take Zb)
        have hZ0_len : (G_short.take Zb).length = Zb := by
          rw [List.length_take, hG_pref.1]; omega
        have hZ0_le : Z0 ≤ Zb := by rw [hZ0_len] at hZ0_spec; exact hZ0_spec.1
        have hG_ge_Z0 : ∀ n, Z0 ≤ n → 0 ≤ G n := by
          intro n hn
          by_cases hlt : n < Zb
          · have h1 := hZ0_spec.2 n hn (by omega)
            rw [(prefixEq_take hG_pref hZb_le_Lparts).2 n hlt] at h1
            exact h1
          · exact hG_ge_Zb n (by omega)
        try dsimp only at hcert
        cases hrip : runInitParts initParts G_short Z0 with
        | none => rw [hrip] at hcert; cases hcert
        | some rp =>
          rcases rp with ⟨prevList, Zprev⟩
          rw [hrip] at hcert
          have hinit_pos : ∀ a ∈ initParts, 1 ≤ a := fun a ha =>
            (hparts_odd a (by rw [hparts_eq]; exact List.mem_append_left _ ha)).1
          rcases runInitParts_spec Lparts initParts G_short prevList Z0 Zprev G
            hinit_pos hG_pref (by omega) hG_ge_Z0 hrip with
            ⟨hprev_pref, hZprev_le, hprev_ge⟩
          set Fprev : FPS := initParts.foldl (fun g a => div1Minus a g) G
          set F : FPS := div1Minus lastA Fprev
          set F_list := div1MinusList lastA prevList
          have hF_pref : PrefixEq Lparts F_list F := prefixEq_div1MinusList hlastA_pos hprev_pref
          try dsimp only at hcert
          rcases of_if_not_false hcert with ⟨hbounds, hcert⟩
          rcases of_if_not_false hcert with ⟨hwinWA_t, hcert⟩
          rcases of_if_not_false hcert with ⟨hwinTA_t, hcert⟩
          rcases of_if_not_false hcert with ⟨hwinDlim_t, hcert⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
          rcases hbounds with ⟨⟨⟨hZprev_WA, hTA_WA⟩, hWA_len⟩, hDlim_TA⟩
          have hF_len : F_list.length = Lparts := hF_pref.1
          have hWA_le : c.WA + lastA ≤ Lparts := by rw [← hF_len]; exact hWA_len
          -- Prove F n ≥ A for all n ≥ WA, then for all n ≥ TA, and F n ≥ 0 for all n > Dlim
          have hF_ge_WA : ∀ n, c.WA ≤ n → c.A ≤ F n :=
            div1Minus_ge_of_window hlastA_pos hprev_ge hZprev_WA (fun n hn1 hn2 => by
              set i := n - c.WA
              have hi_len : i < ((F_list.drop c.WA).take lastA).length := by
                rw [List.length_take, List.length_drop, hF_len]; omega
              have hmem := List.getElem_mem hi_len
              have hge : c.A ≤ ((F_list.drop c.WA).take lastA)[i] := by
                simpa using List.all_eq_true.mp hwinWA_t _ hmem
              rw [List.getElem_take, List.getElem_drop,
                ← getD_eq_getElem_int (by rw [hF_len]; omega),
                show c.WA + i = n by omega,
                hF_pref.2 n (by omega)] at hge
              exact hge)
          have hF_ge_TA : ∀ n, c.TA ≤ n → c.A ≤ F n := by
            intro n hn
            by_cases hlt : n < c.WA
            · set i := n - c.TA
              have hi_len : i < ((F_list.drop c.TA).take (c.WA - c.TA)).length := by
                rw [List.length_take, List.length_drop, hF_len]; omega
              have hmem := List.getElem_mem hi_len
              have hge : c.A ≤ ((F_list.drop c.TA).take (c.WA - c.TA))[i] := by
                simpa using List.all_eq_true.mp hwinTA_t _ hmem
              rw [List.getElem_take, List.getElem_drop,
                ← getD_eq_getElem_int (by rw [hF_len]; omega),
                show c.TA + i = n by omega,
                hF_pref.2 n (by omega)] at hge
              exact hge
            · exact hF_ge_WA n (by omega)
          have hF_hi : ∀ n, c.Dlim < n → 0 ≤ F n := by
            intro n hn
            by_cases hlt : n < c.TA
            · set i := n - (c.Dlim + 1)
              have hi_len : i < ((F_list.drop (c.Dlim + 1)).take (c.TA - (c.Dlim + 1))).length := by
                rw [List.length_take, List.length_drop, hF_len]; omega
              have hmem := List.getElem_mem hi_len
              have hge : 0 ≤ ((F_list.drop (c.Dlim + 1)).take (c.TA - (c.Dlim + 1)))[i] := by
                simpa using List.all_eq_true.mp hwinDlim_t _ hmem
              rw [List.getElem_take, List.getElem_drop,
                ← getD_eq_getElem_int (by rw [hF_len]; omega),
                show c.Dlim + 1 + i = n by omega,
                hF_pref.2 n (by omega)] at hge
              exact hge
            · exact le_trans hAnn (hF_ge_TA n (by omega))
          -- Relate mulFPS (partFPS (oddGeB c.u)) F to marginFPS c.k
          have hmargin_eq : ∀ n : Nat,
              (b c.k n : Int) - (b (c.k + 1) n : Int) =
              mulFPS (partFPS (oddGeB c.u)) F n := by
            intro n
            rw [bFPS_eq (by omega), bFPS_eq (by omega)]
            have hsub : mulFPS oddPartsFPS (bRatioFPS c.k) n -
                mulFPS oddPartsFPS (bRatioFPS (c.k + 1)) n =
                mulFPS oddPartsFPS R n := by
              unfold R marginRatio
              rw [mulFPS_sub_right]; rfl
            rw [hsub]
            have hS_nd : (c.base ++ parts).Nodup := by
              refine List.nodup_append.mpr ⟨hbase_nd, (nodup_oddLtList c.u).filter _, ?_⟩
              intro a ha1 b hb2 hab
              subst hab
              exact (hparts_odd a hb2).2.2.2 ha1
            have hS_odd : ∀ a ∈ c.base ++ parts, 1 ≤ a ∧ isOddB a = true := by
              intro a ha
              rcases List.mem_append.mp ha with h1 | h2
              · have := (hbase_props a h1).1
                exact ⟨by omega, by simp [isOddB, this]⟩
              · have := hparts_odd a h2
                exact ⟨this.1, by simp [isOddB, this.2.1]⟩
            have hfac := partFPS_remove_list (P := isOddB) (c.base ++ parts) hS_nd hS_odd
            have hpred : (fun x => isOddB x && !(x ∈ c.base ++ parts)) = oddGeB c.u := by
              funext x
              unfold isOddB oddGeB
              by_cases hx : x % 2 = 1
              · by_cases hlt : x < c.u
                · have hmem : x ∈ c.base ++ parts := by
                    by_cases hb : x ∈ c.base
                    · exact List.mem_append_left _ hb
                    · refine List.mem_append_right _ ?_
                      simp only [parts, List.mem_filter, Bool.not_eq_true',
                        decide_eq_false_iff_not, mem_oddLtList huodd]
                      exact ⟨⟨hx, hlt⟩, hb⟩
                  have hnotge : ¬ c.u ≤ x := by omega
                  simp [hx, hmem, hnotge]
                · have hnotmem : x ∉ c.base ++ parts := by
                    intro hm
                    rcases List.mem_append.mp hm with h1 | h2
                    · have := (hbase_props x h1).2.1; omega
                    · have := (hparts_odd x h2).2.2.1; omega
                  have hge : c.u ≤ x := by omega
                  simp [hx, hnotmem, hge]
              · have hx_b : (x % 2 == 1) = false := beq_false_of_ne hx
                simp [hx_b]
            rw [hpred] at hfac
            have hF_eq : F = (c.base ++ parts).foldr div1Minus R := by
              unfold F Fprev G
              rw [hparts_eq, List.foldr_append, List.foldr_append, List.foldr_cons,
                List.foldr_nil, foldl_div1Minus_eq_foldr]
              have hcomm : ∀ (S : List Nat) (a : Nat) (f : FPS),
                  div1Minus a (S.foldr div1Minus f) = S.foldr div1Minus (div1Minus a f) := by
                intro S a f; induction S with
                | nil => rfl
                | cons b T ih => simp only [List.foldr_cons, ← ih, div1Minus_comm]
              have hcomm_lists : ∀ (S T : List Nat) (f : FPS),
                  S.foldr div1Minus (T.foldr div1Minus f) =
                  T.foldr div1Minus (S.foldr div1Minus f) := by
                intro S T f; induction S with
                | nil => rfl
                | cons a S' ih => simp only [List.foldr_cons, ih, hcomm]
              rw [hcomm initParts lastA, hcomm c.base lastA, hcomm_lists initParts c.base]
            have hodd_mul : mulFPS oddPartsFPS R = mulFPS (partFPS (oddGeB c.u)) F := by
              unfold oddPartsFPS
              rw [hfac, hF_eq]
              have hmove : ∀ (S : List Nat) (g₁ g₂ : FPS),
                  mulFPS (S.foldr div1Minus g₁) g₂ = mulFPS g₁ (S.foldr div1Minus g₂) := by
                intro S g₁ g₂; induction S with
                | nil => rfl
                | cons a T ih =>
                  simp only [List.foldr_cons]
                  rw [← div1Minus_mulFPS_left, ih, div1Minus_mulFPS_right]
              exact hmove (c.base ++ parts) (partFPS (oddGeB c.u)) R
            rw [hodd_mul]
          -- Unpack Stage 3: transfer condition on F_list.take (Dlim + 1)
          set fPref := F_list.take (c.Dlim + 1)
          have hfPref_pref : PrefixEq (c.Dlim + 1) fPref F :=
            prefixEq_take hF_pref (by omega)
          try dsimp only at hcert
          rcases hscan : scanFPrefix 0 fPref with ⟨okOdd, minNeg, sumNeg⟩
          rw [hscan] at hcert
          try dsimp only at hcert
          rcases of_if_not_false hcert with ⟨hsc_ok, hcert⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hsc_ok
          rcases hsc_ok with ⟨hokOdd, hsumNeg_le⟩
          have hsc_spec := scanFPrefix_spec fPref 0 fPref rfl (Nat.zero_le _)
          rw [hscan] at hsc_spec
          dsimp only at hsc_spec
          rcases hsc_spec with ⟨hneg_odd_raw, hsum_raw, hmin_raw⟩
          -- Check okTrans
          set okTrans : Bool :=
            if sumNeg == 0 then true
            else if minNeg + c.u < c.TA then
              checkEvenOffsetsGe c.A ((F_list.drop (minNeg + c.u)).take (c.TA - (minNeg + c.u)))
            else true
          try dsimp only at hcert
          rcases of_if_not_false hcert with ⟨htr_true, hcert⟩
          -- Prove margin ≥ 0 for all n > Dlim!
          have hmargin_hi : ∀ n, c.Dlim < n → 0 ≤ mulFPS (partFPS (oddGeB c.u)) F n := by
            by_cases hsn0 : sumNeg = 0
            · have hF_all_nn : ∀ m, 0 ≤ F m := by
                intro m
                by_cases hm : m ≤ c.Dlim
                · by_contra hlt
                  have hlt' : fPref.getD m 0 < 0 := by
                    rw [hfPref_pref.2 m (by omega)]; omega
                  have hmem : m ∈ (Finset.range fPref.length).filter
                      (fun r => 0 ≤ r ∧ fPref.getD r 0 < 0) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hfPref_pref.1]; omega),
                      Nat.zero_le _, hlt'⟩
                  have hle := Finset.single_le_sum (f := fun r => -fPref.getD r 0)
                    (fun r hr => by simp only [Finset.mem_filter] at hr; linarith) hmem
                  linarith
                · exact hF_hi m (by omega)
              intro n _
              unfold mulFPS
              refine Finset.sum_nonneg fun i _ =>
                mul_nonneg (by unfold partFPS; omega) (hF_all_nn (n - i))
            · have hsn_pos : 0 < sumNeg := by
                have hnn : 0 ≤ sumNeg := by
                  rw [hsum_raw]
                  refine Finset.sum_nonneg fun r hr => by
                    simp only [Finset.mem_filter] at hr; linarith
                omega
              have hminNeg_odd : minNeg % 2 = 1 := by
                have hmin_mem : ∀ (idx : Nat) (xs : List Int),
                    xs = fPref.drop idx → idx ≤ fPref.length →
                    let (okO, mn, sn) := scanFPrefix idx xs
                    okO = true → 0 < sn → mn % 2 = 1 := by
                  intro idx xs
                  induction xs generalizing idx with
                  | nil => intro _ _ _ hsn; simp [scanFPrefix] at hsn
                  | cons x tl ih =>
                    intro hxs hidx
                    have hidx_lt : idx < fPref.length := by
                      by_contra hge
                      have : fPref.drop idx = [] := List.drop_eq_nil_of_le (by omega)
                      rw [this] at hxs; cases hxs
                    have htl_eq : tl = fPref.drop (idx + 1) := by
                      have hd := List.drop_eq_getElem_cons hidx_lt
                      rw [hd] at hxs; exact (List.cons.inj hxs).2
                    unfold scanFPrefix
                    rcases hsc' : scanFPrefix (idx + 1) tl with ⟨oR, mR, sR⟩
                    dsimp only
                    by_cases hx : x < 0
                    · simp only [hx, ↓reduceIte]
                      by_cases hsr : (sR == 0) = true
                      · simp only [hsr, ↓reduceIte]
                        intro hok _; simp only [Bool.and_eq_true, beq_iff_eq] at hok; exact hok.1
                      · simp only [hsr, ↓reduceIte]
                        intro hok _
                        simp only [Bool.and_eq_true, beq_iff_eq] at hok
                        have hsR_pos : 0 < sR := by
                          have hspec' := scanFPrefix_spec fPref (idx + 1) tl htl_eq (by omega)
                          rw [hsc'] at hspec'; dsimp only at hspec'
                          have hnn : 0 ≤ sR := by
                            rw [hspec'.2.1]; refine Finset.sum_nonneg fun r hr => by
                              simp only [Finset.mem_filter] at hr; linarith
                          have hne0 : sR ≠ 0 := fun e => hsr (beq_iff_eq.mpr e)
                          omega
                        have hmR := ih (idx + 1) htl_eq (by omega)
                        rw [hsc'] at hmR; dsimp only at hmR
                        have hmR_odd := hmR hok.2 hsR_pos
                        by_cases hle : idx ≤ mR
                        · rw [min_eq_left hle]; exact hok.1
                        · rw [min_eq_right (by omega)]; exact hmR_odd
                    · simp only [hx, ↓reduceIte]
                      intro hok hpos
                      have hmR := ih (idx + 1) htl_eq (by omega)
                      rw [hsc'] at hmR; dsimp only at hmR
                      exact hmR hok hpos
                have h := hmin_mem 0 fPref rfl (Nat.zero_le _)
                rw [hscan] at h; dsimp only at h
                exact h hokOdd hsn_pos
              refine transfer_nonneg (u := c.u) (Dlim := c.Dlim) (minNeg := minNeg)
                (A := c.A) (by omega) hAnn hF_hi ?_ ?_ ?_ ?_
              · intro r hr hFr
                exact hneg_odd_raw hokOdd r (Nat.zero_le _) (by rw [hfPref_pref.1]; omega)
                  (by rw [hfPref_pref.2 r (by omega)]; exact hFr)
              · intro r hr hFr
                exact hmin_raw hsn_pos r (Nat.zero_le _) (by rw [hfPref_pref.1]; omega)
                  (by rw [hfPref_pref.2 r (by omega)]; exact hFr)
              · have hsum_eq : ∑ r ∈ (Finset.range (c.Dlim + 1)).filter (fun r => F r < 0), -F r = sumNeg := by
                  rw [hsum_raw, hfPref_pref.1]
                  have hfi : (Finset.range (c.Dlim + 1)).filter (fun r => F r < 0) =
                      (Finset.range (c.Dlim + 1)).filter (fun r => 0 ≤ r ∧ fPref.getD r 0 < 0) := by
                    ext r; simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_le, true_and]
                    constructor
                    · rintro ⟨hr, h⟩; exact ⟨hr, by rw [hfPref_pref.2 r hr]; exact h⟩
                    · rintro ⟨hr, h⟩; exact ⟨hr, by rw [← hfPref_pref.2 r hr]; exact h⟩
                  rw [hfi]
                  refine Finset.sum_congr rfl fun r hr => ?_
                  simp only [Finset.mem_filter, Finset.mem_range] at hr
                  rw [hfPref_pref.2 r hr.1]
                linarith
              · intro s hs hseven
                by_cases hlt : s < c.TA
                · have hlt_start : minNeg + c.u < c.TA := by omega
                  have hsn0_b : (sumNeg == 0) = false := beq_false_of_ne hsn0
                  unfold okTrans at htr_true
                  simp only [hsn0_b, Bool.false_eq_true, ↓reduceIte, hlt_start] at htr_true
                  set sl := (F_list.drop (minNeg + c.u)).take (c.TA - (minNeg + c.u))
                  have hsl_len : sl.length = c.TA - (minNeg + c.u) := by
                    rw [List.length_take, List.length_drop, hF_pref.1]
                    have : c.TA ≤ Lparts := by rw [hF_pref.1] at hWA_len; omega
                    omega
                  have hi : s - (minNeg + c.u) < sl.length := by omega
                  have hpar : (s - (minNeg + c.u)) % 2 = 0 := by omega
                  have hge := checkEvenOffsetsGe_spec c.A sl htr_true (s - (minNeg + c.u)) hi hpar
                  rw [getD_eq_getElem_int hi, List.getElem_take, List.getElem_drop,
                    ← getD_eq_getElem_int (by rw [hF_pref.1]; omega),
                    show minNeg + c.u + (s - (minNeg + c.u)) = s by omega,
                    hF_pref.2 s (by rw [hF_pref.1] at hWA_len; omega)] at hge
                  exact hge
                · exact hF_ge_TA s (by omega)
          -- Unpack Stage 4: exact prefix D[0..Dlim]
          set cm := cmax c.k
          try dsimp only at hcert
          rcases of_if_not_false hcert with ⟨hcm, hcert⟩
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hcm
          set tailOdds := oddRange c.u c.Dlim
          set D_list := tailOdds.foldr div1MinusList fPref
          have hD_pref : PrefixEq (c.Dlim + 1) D_list (tailOdds.foldr div1Minus F) :=
            prefixEq_foldr_div1MinusList tailOdds
              (fun a ha => by rcases (mem_oddRange huodd).mp ha with ⟨ha_odd, _, _⟩; omega)
              hfPref_pref
          have hD_check := checkDPrefix_spec c.k cm D_list 0 D_list rfl (Nat.zero_le _) hcert
          -- Final equivalence for all n ≠ c.k + 1
          intro n hne
          have hlt_iff : b c.k n < b (c.k + 1) n ↔
              (b c.k n : Int) - (b (c.k + 1) n : Int) < 0 := by omega
          rw [hlt_iff, hmargin_eq n]
          by_cases hnD : n ≤ c.Dlim
          · rw [mulFPS_oddGe_eq_prefix huodd F hnD,
              ← hD_pref.2 n (by omega)]
            exact hD_check n (Nat.zero_le _) (by rw [hD_pref.1]; omega) hne
          · have hnn := hmargin_hi n (by omega)
            constructor
            · intro hlt; omega
            · rintro ⟨h1, h2, _⟩
              rcases hcm with hlt3 | hleD
              · omega
              · omega

/-! ## Section 8: Sharded pure-kernel verification (`DChunkChain` + `PartsChain`)

Splits the expensive `marginNumsList k` + `evalMarginRatio` + `runInitParts` reduction
across independent `decide +kernel` theorems so Lean's kernel WHNF cache is reclaimed
after every chunk and peak memory stays low even at `k = 60`. -/

/-- Extract `(E, periodFold (2 * E) numE)` and accumulate `div1MinusList (2 * E) (padZero Lparts numE)`
across non-empty buckets of a `d`-chunk, verifying every non-empty bucket has length `≤ J`. -/
def extractPiR (J Lparts : Nat) :
    Nat → List (List Int × List Int) → List (Nat × List Int) → List Int →
      Option (List (Nat × List Int) × List Int)
  | _, [], accPi, accR => some (accPi, accR)
  | E, (ev, od) :: rest, accPi, accR =>
    if ev.isEmpty && od.isEmpty then
      extractPiR J Lparts (E + 1) rest accPi accR
    else
      let numE := trimZeros (interleaveEvenOdd ev od)
      if numE.length > J then none
      else
        let piE := periodFold (2 * E) numE
        let termR := div1MinusList (2 * E) (padZero Lparts numE)
        extractPiR J Lparts (E + 1) rest ((E, piE) :: accPi) (addList accR termR)

/-- Sum of periodic contributions for bucket `E` stored in an association list `pis`. -/
def piLookupFPS (pis : List (Nat × List Int)) (E : Nat) : FPS :=
  fun n => (pis.map (fun p => if p.1 = E then periodicFPS p.2 n else 0)).sum

private lemma div1Minus_finset_sum {ι : Type*} (a : Nat) (I : Finset ι) (F : ι → FPS) (n : Nat) :
    div1Minus a (fun m => ∑ x ∈ I, F x m) n = ∑ x ∈ I, div1Minus a (F x) n := by
  unfold div1Minus
  rw [mulFPS_finset_sum_right]

private lemma extractPiR_spec (J Lparts : Nat) :
    ∀ (E0 : Nat) (bs : List (List Int × List Int))
      (accPi pi_out : List (Nat × List Int)) (accR R_out : List Int) (fR : FPS),
      1 ≤ E0 →
      PrefixEq Lparts accR fR →
      extractPiR J Lparts E0 bs accPi accR = some (pi_out, R_out) →
      (∀ p ∈ pi_out, p ∈ accPi ∨ (E0 ≤ p.1 ∧ p.1 < E0 + bs.length ∧ p.2.length = 2 * p.1)) ∧
      (∀ E n, J ≤ n →
        piLookupFPS pi_out E n = piLookupFPS accPi E n +
          ∑ idx ∈ Finset.range bs.length,
            if E0 + idx = E then div1Minus (2 * (E0 + idx)) (bucketFPS bs idx) n else 0) ∧
      PrefixEq Lparts R_out
        (fun n => fR n + ∑ idx ∈ Finset.range bs.length,
          div1Minus (2 * (E0 + idx)) (bucketFPS bs idx) n)
  | E0, [], accPi, pi_out, accR, R_out, fR, _, haccR, h => by
    simp only [extractPiR, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨fun p hp => Or.inl hp, ?_, ?_⟩
    · intro E n _; simp
    · refine ⟨haccR.1, fun i hi => ?_⟩
      simpa using haccR.2 i hi
  | E0, (ev, od) :: rest, accPi, pi_out, accR, R_out, fR, hE0, haccR, h => by
    unfold extractPiR at h
    by_cases hemp : (ev.isEmpty && od.isEmpty) = true
    · simp only [hemp, ↓reduceIte] at h
      have hev : ev = [] := by
        simp only [Bool.and_eq_true] at hemp
        cases ev <;> simp_all
      have hod : od = [] := by
        simp only [Bool.and_eq_true] at hemp
        cases od <;> simp_all
      have hb0 : bucketFPS ((ev, od) :: rest) 0 = zeroFPS := by
        subst hev; subst hod
        funext m
        unfold bucketFPS
        simp [interleaveEvenOdd, interleaveOddOnly, polyFPS, zeroFPS]
      have hdiv0 : ∀ n, div1Minus (2 * E0) (bucketFPS ((ev, od) :: rest) 0) n = 0 := fun n => by
        rw [hb0]; unfold div1Minus mulFPS zeroFPS; simp
      rcases extractPiR_spec J Lparts (E0 + 1) rest accPi pi_out accR R_out fR (by omega) haccR h with
        ⟨hmem, hpi, hR⟩
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rcases hmem p hp with h1 | ⟨h1, h2, h3⟩
        · exact Or.inl h1
        · exact Or.inr ⟨by omega, by simp; omega, h3⟩
      · intro E n hn
        rw [hpi E n hn, List.length_cons, Finset.sum_range_succ']
        simp only [Nat.add_zero, hdiv0 n, ite_self, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        have hstep : E0 + (t + 1) = E0 + 1 + t := by omega
        have hbk : bucketFPS ((ev, od) :: rest) (t + 1) = bucketFPS rest t := rfl
        rw [hstep, hbk]
      · refine ⟨hR.1, fun i hi => ?_⟩
        rw [hR.2 i hi]
        dsimp only
        rw [List.length_cons, Finset.sum_range_succ']
        simp only [Nat.add_zero, hdiv0 i, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        have hstep : E0 + (t + 1) = E0 + 1 + t := by omega
        have hbk : bucketFPS ((ev, od) :: rest) (t + 1) = bucketFPS rest t := rfl
        rw [hstep, hbk]
    · simp only [hemp, ↓reduceIte] at h
      set numE := trimZeros (interleaveEvenOdd ev od)
      by_cases hlen : numE.length > J
      · simp only [hlen, ↓reduceIte] at h; cases h
      · simp only [hlen, ↓reduceIte] at h
        have hnum_le : numE.length ≤ J := by omega
        have hpoly : polyFPS numE = bucketFPS ((ev, od) :: rest) 0 := by
          unfold bucketFPS numE
          exact polyFPS_trimZeros (interleaveEvenOdd ev od)
        set piE := periodFold (2 * E0) numE
        set termR := div1MinusList (2 * E0) (padZero Lparts numE)
        have htermR : PrefixEq Lparts termR (div1Minus (2 * E0) (bucketFPS ((ev, od) :: rest) 0)) := by
          rw [← hpoly]
          exact prefixEq_div1MinusList (by omega) (prefixEq_padZero rfl)
        have haccR' : PrefixEq Lparts (addList accR termR)
            (addFPS fR (div1Minus (2 * E0) (bucketFPS ((ev, od) :: rest) 0))) :=
          prefixEq_addList haccR htermR
        rcases extractPiR_spec J Lparts (E0 + 1) rest ((E0, piE) :: accPi) pi_out
            (addList accR termR) R_out
            (addFPS fR (div1Minus (2 * E0) (bucketFPS ((ev, od) :: rest) 0)))
            (by omega) haccR' h with ⟨hmem, hpi, hR⟩
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          rcases hmem p hp with h1 | ⟨h1, h2, h3⟩
          · rcases List.mem_cons.mp h1 with rfl | h1'
            · exact Or.inr ⟨le_refl _, by simp, periodFold_length (by omega) numE⟩
            · exact Or.inl h1'
          · exact Or.inr ⟨by omega, by simp; omega, h3⟩
        · intro E n hn
          rw [hpi E n hn, List.length_cons, Finset.sum_range_succ']
          have hlook : piLookupFPS ((E0, piE) :: accPi) E n =
              (if E0 = E then periodicFPS piE n else 0) + piLookupFPS accPi E n := rfl
          rw [hlook]
          have hper : periodicFPS piE n = div1Minus (2 * E0) (bucketFPS ((ev, od) :: rest) 0) n := by
            rw [← hpoly]
            exact (div1Minus_polyFPS_eq_periodic (by omega) numE (by omega)).symm
          rw [hper]
          have htail : ∑ t ∈ Finset.range rest.length,
              (if E0 + 1 + t = E then div1Minus (2 * (E0 + 1 + t)) (bucketFPS rest t) n else 0) =
              ∑ t ∈ Finset.range rest.length,
                if E0 + (t + 1) = E then div1Minus (2 * (E0 + (t + 1))) (bucketFPS ((ev, od) :: rest) (t + 1)) n else 0 := by
            refine Finset.sum_congr rfl fun t _ => ?_
            have hstep : E0 + (t + 1) = E0 + 1 + t := by omega
            have hbk : bucketFPS ((ev, od) :: rest) (t + 1) = bucketFPS rest t := rfl
            rw [hstep, hbk]
          rw [htail]; simp only [Nat.add_zero]; ring
        · refine ⟨hR.1, fun i hi => ?_⟩
          rw [hR.2 i hi]
          dsimp only
          rw [List.length_cons, Finset.sum_range_succ']
          unfold addFPS
          have htail : ∑ t ∈ Finset.range rest.length,
              div1Minus (2 * (E0 + 1 + t)) (bucketFPS rest t) i =
              ∑ t ∈ Finset.range rest.length,
                div1Minus (2 * (E0 + (t + 1))) (bucketFPS ((ev, od) :: rest) (t + 1)) i := by
            refine Finset.sum_congr rfl fun t _ => ?_
            have hstep : E0 + (t + 1) = E0 + 1 + t := by omega
            have hbk : bucketFPS ((ev, od) :: rest) (t + 1) = bucketFPS rest t := rfl
            rw [hstep, hbk]
          rw [htail]; simp only [Nat.add_zero]; ring

/-- Pure-boolean verifier for one sharded `d`-chunk covering `d .. d + rem - 1`. -/
def checkDChunk (k rem d J Lparts : Nat) (b_hi b_next : List Int)
    (pi_out : List (Nat × List Int)) (R_out : List Int) : Bool :=
  let res := accByDChunk k rem d b_hi (List.replicate (k + 1) ([], []))
  if !(res.1 == b_next) then false
  else
    match extractPiR J Lparts 1 res.2 [] (List.replicate Lparts 0) with
    | none => false
    | some (pi', R') => pi' == pi_out && R' == R_out

/-- Inductive chain of separately kernel-verified `d`-chunks covering `[d, d_end)`. -/
inductive DChunkChain (k J Lparts : Nat) :
    Nat → Nat → List Int → List (List (Nat × List Int)) → List (List Int) → Prop
  | nil (d : Nat) (b_hi : List Int) :
      DChunkChain k J Lparts d d b_hi [] []
  | cons {d rem d_end : Nat} {b_hi b_next : List Int}
      {pi_c : List (Nat × List Int)} {R_c : List Int}
      {pi_rest : List (List (Nat × List Int))} {R_rest : List (List Int)} :
      checkDChunk k rem d J Lparts b_hi b_next pi_c R_c = true →
      DChunkChain k J Lparts (d + rem) d_end b_next pi_rest R_rest →
      DChunkChain k J Lparts d d_end b_hi (pi_c :: pi_rest) (R_c :: R_rest)

private lemma DChunkChain_le {k J Lparts d d_end : Nat} {b_hi : List Int}
    {pi_chunks : List (List (Nat × List Int))} {R_chunks : List (List Int)}
    (h : DChunkChain k J Lparts d d_end b_hi pi_chunks R_chunks) : d ≤ d_end := by
  induction h with
  | nil _ _ => exact le_refl _
  | cons _ _ ih => omega

private lemma DChunkChain_spec {k J Lparts d d_end : Nat} {b_hi : List Int}
    {pi_chunks : List (List (Nat × List Int))} {R_chunks : List (List Int)}
    (hchain : DChunkChain k J Lparts d d_end b_hi pi_chunks R_chunks)
    (hend : d_end ≤ k / 2 + 1)
    (hbhi : 2 * d ≤ k → PrefixEq ((k - 2 * d) * d + 1) b_hi (boxFPS (k - 2 * d) d)) :
    (∀ pc ∈ pi_chunks, ∀ p ∈ pc, 1 ≤ p.1 ∧ p.1 ≤ k + 1 ∧ p.2.length = 2 * p.1) ∧
    (∀ E, 1 ≤ E → E ≤ k + 1 → ∀ n, J ≤ n →
      (pi_chunks.map (fun pc => piLookupFPS pc E n)).sum =
        ∑ t ∈ Finset.range (d_end - d), div1Minus (2 * E) (dStepBucketFPS k (d + t) E) n) ∧
    (∀ Rc ∈ R_chunks, Rc.length = Lparts) ∧
    (∀ i < Lparts,
      (R_chunks.map (fun Rc => Rc.getD i 0)).sum =
        ∑ t ∈ Finset.range (d_end - d), ∑ idx ∈ Finset.range (k + 1),
          div1Minus (2 * (idx + 1)) (dStepBucketFPS k (d + t) (idx + 1)) i) := by
  induction hchain with
  | nil d0 b0 =>
    refine ⟨fun _ h => by simp at h, ?_, fun _ h => by simp at h, ?_⟩
    · intro E _ _ n _; simp
    · intro i _; simp
  | @cons d0 rem d_end b0 b1 pi_c R_c pi_rest R_rest hck hrest ih =>
    have hd_le : d0 + rem ≤ d_end := DChunkChain_le hrest
    unfold checkDChunk at hck
    dsimp only at hck
    set res := accByDChunk k rem d0 b0 (List.replicate (k + 1) ([], []))
    rcases of_if_not_false hck with ⟨hb1_eq_b, hck⟩
    have hb1_eq : res.1 = b1 := eq_of_beq hb1_eq_b
    cases hex : extractPiR J Lparts 1 res.2 [] (List.replicate Lparts 0) with
    | none => rw [hex] at hck; cases hck
    | some pr =>
      rcases pr with ⟨pi', R'⟩
      rw [hex] at hck
      simp only [Bool.and_eq_true, beq_iff_eq] at hck
      rcases hck with ⟨rfl, rfl⟩
      rcases accByDChunk_spec k rem d0 (by omega) b0 (List.replicate (k + 1) ([], []))
          List.length_replicate hbhi with ⟨hlen_res, hb1_spec, hbuck_res⟩
      have hb1_next : 2 * (d0 + rem) ≤ k →
          PrefixEq ((k - 2 * (d0 + rem)) * (d0 + rem) + 1) b1 (boxFPS (k - 2 * (d0 + rem)) (d0 + rem)) := by
        rw [← hb1_eq]; exact hb1_spec
      rcases ih hend hb1_next with ⟨hmem_r, hpi_r, hRlen_r, hR_r⟩
      have hinitR : PrefixEq Lparts (List.replicate Lparts 0) zeroFPS :=
        ⟨List.length_replicate, fun i hi => by
          rw [getD_eq_getElem_int (by simp; omega), List.getElem_replicate]; rfl⟩
      rcases extractPiR_spec J Lparts 1 res.2 [] pi' (List.replicate Lparts 0) R' zeroFPS
          (le_refl 1) hinitR hex with ⟨hmem_c, hpi_c, hR_c⟩
      have hbuck_zero : ∀ j < k + 1, ∀ m,
          bucketFPS (List.replicate (k + 1) (([] : List Int), ([] : List Int))) j m = 0 := by
        intro j hj m
        unfold bucketFPS
        rw [getD_eq_getElem' (by simp; omega), List.getElem_replicate]
        simp [interleaveEvenOdd, interleaveOddOnly, polyFPS]
      have hbuck_eq : ∀ j < k + 1,
          bucketFPS res.2 j = fun m => ∑ t ∈ Finset.range rem, dStepBucketFPS k (d0 + t) (j + 1) m := by
        intro j hj
        funext m
        rw [hbuck_res j hj m, hbuck_zero j hj m, zero_add]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro pc hpc p hp
        rcases List.mem_cons.mp hpc with rfl | hpc'
        · rcases hmem_c p hp with hnil | ⟨h1, h2, h3⟩
          · simp at hnil
          · exact ⟨h1, by rw [hlen_res] at h2; omega, h3⟩
        · exact hmem_r pc hpc' p hp
      · intro E hE1 hE2 n hn
        simp only [List.map_cons, List.sum_cons]
        rw [hpi_c E n hn, hpi_r E hE1 hE2 n hn]
        have hzero_pi : piLookupFPS [] E n = 0 := rfl
        rw [hzero_pi, zero_add, hlen_res]
        have hsingle : (∑ idx ∈ Finset.range (k + 1),
            if 1 + idx = E then div1Minus (2 * (1 + idx)) (bucketFPS res.2 idx) n else 0) =
            ∑ t ∈ Finset.range rem, div1Minus (2 * E) (dStepBucketFPS k (d0 + t) E) n := by
          rw [Finset.sum_eq_single (E - 1)]
          · have h1E : 1 + (E - 1) = E := by omega
            have hE1_eq : (E - 1) + 1 = E := by omega
            simp only [h1E, ↓reduceIte]
            rw [hbuck_eq (E - 1) (by omega), hE1_eq]
            exact div1Minus_finset_sum (2 * E) (Finset.range rem)
              (fun t => dStepBucketFPS k (d0 + t) E) n
          · intro idx _ hne
            have : ¬ 1 + idx = E := by omega
            simp [this]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        rw [hsingle]
        have hsplit : d_end - d0 = rem + (d_end - (d0 + rem)) := by omega
        rw [hsplit, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [show d0 + (rem + t) = d0 + rem + t by omega]
      · intro Rc hRc
        rcases List.mem_cons.mp hRc with rfl | hRc'
        · exact hR_c.1
        · exact hRlen_r Rc hRc'
      · intro i hi
        simp only [List.map_cons, List.sum_cons]
        rw [hR_c.2 i hi, hR_r i hi]
        dsimp only
        simp only [zeroFPS, zero_add]
        rw [show res.2.length = k + 1 from hlen_res]
        have hswap : (∑ idx ∈ Finset.range (k + 1),
            div1Minus (2 * (1 + idx)) (bucketFPS res.2 idx) i) =
            ∑ t ∈ Finset.range rem, ∑ idx ∈ Finset.range (k + 1),
              div1Minus (2 * (idx + 1)) (dStepBucketFPS k (d0 + t) (idx + 1)) i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx hidx => ?_
          have hidx' : idx < k + 1 := Finset.mem_range.mp hidx
          rw [show 1 + idx = idx + 1 by omega, hbuck_eq idx hidx']
          exact div1Minus_finset_sum (2 * (idx + 1)) (Finset.range rem)
            (fun t => dStepBucketFPS k (d0 + t) (idx + 1)) i
        rw [hswap]
        have hsplit : d_end - d0 = rem + (d_end - (d0 + rem)) := by omega
        rw [hsplit, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [show d0 + (rem + t) = d0 + rem + t by omega]

/-- Add a single `(E, v)` entry into a dense `(E, cur)` association list. -/
def addPiEntry (E : Nat) (v : List Int) : List (Nat × List Int) → List (Nat × List Int)
  | [] => []
  | (E', cur) :: rest =>
    if E == E' then (E', addList cur v) :: rest
    else (E', cur) :: addPiEntry E v rest

def addPiChunk (acc : List (Nat × List Int)) (chunk : List (Nat × List Int)) :
    List (Nat × List Int) :=
  chunk.foldl (fun a p => addPiEntry p.1 p.2 a) acc

def mergePiChunks (k : Nat) (pi_chunks : List (List (Nat × List Int))) :
    List (Nat × List Int) :=
  pi_chunks.foldl addPiChunk
    ((List.range (k + 1)).map (fun idx => (idx + 1, List.replicate (2 * (idx + 1)) 0)))

def sumRChunks (Lparts : Nat) (R_chunks : List (List Int)) : List Int :=
  R_chunks.foldl addList (List.replicate Lparts 0)

/-- Verify that `pi_tot` and `R_tot` equal the merged outputs of all `d`-chunks. -/
def checkMergePiR (k Lparts : Nat) (pi_chunks : List (List (Nat × List Int)))
    (R_chunks : List (List Int)) (pi_tot : List (Nat × List Int)) (R_tot : List Int) : Bool :=
  mergePiChunks k pi_chunks == pi_tot && sumRChunks Lparts R_chunks == R_tot

private lemma addPiEntry_spec (E : Nat) (v : List Int) (hE : 1 ≤ E) (hv : v.length = 2 * E) :
    ∀ (acc : List (Nat × List Int)),
      (acc.map Prod.fst).Nodup →
      (∀ p ∈ acc, p.2.length = 2 * p.1) →
      E ∈ acc.map Prod.fst →
      (addPiEntry E v acc).map Prod.fst = acc.map Prod.fst ∧
      (∀ p ∈ addPiEntry E v acc, p.2.length = 2 * p.1) ∧
      (∀ E0 n, piLookupFPS (addPiEntry E v acc) E0 n =
        piLookupFPS acc E0 n + if E = E0 then periodicFPS v n else 0)
  | [], _, _, hmem => by simp at hmem
  | (E', cur) :: rest, hnd, hlen, hmem => by
    unfold addPiEntry
    by_cases hEq : E = E'
    · subst hEq
      have hbeq : (E == E) = true := beq_self_eq_true E
      simp only [hbeq, ↓reduceIte]
      have hcur : cur.length = 2 * E := hlen (E, cur) (by simp)
      refine ⟨rfl, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · dsimp only; rw [addList_length, hcur, hv, Nat.max_self]
        · exact hlen p (List.mem_cons_of_mem _ hp')
      · intro E0 n
        unfold piLookupFPS
        simp only [List.map_cons, List.sum_cons]
        by_cases hE0 : E = E0
        · simp only [hE0, ↓reduceIte]
          rw [periodicFPS_addList_eq (by omega) hcur hv n]; ring
        · simp only [hE0, ↓reduceIte]; ring
    · have hbeq : (E == E') = false := beq_false_of_ne hEq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hnd_r : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
      have hlen_r : ∀ p ∈ rest, p.2.length = 2 * p.1 := fun p hp => hlen p (List.mem_cons_of_mem _ hp)
      have hmem_r : E ∈ rest.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at hmem
        rcases hmem with rfl | h'
        · exact absurd rfl hEq
        · exact h'
      rcases addPiEntry_spec E v hE hv rest hnd_r hlen_r hmem_r with ⟨hm, hl, hlook⟩
      refine ⟨by simp [hm], ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hlen (E', cur) (by simp)
        · exact hl p hp'
      · intro E0 n
        unfold piLookupFPS at hlook ⊢
        simp only [List.map_cons, List.sum_cons]
        rw [hlook E0 n]; ring

private lemma addPiChunk_spec (chunk : List (Nat × List Int)) :
    ∀ (acc : List (Nat × List Int)),
      (acc.map Prod.fst).Nodup →
      (∀ p ∈ acc, p.2.length = 2 * p.1) →
      (∀ p ∈ chunk, 1 ≤ p.1 ∧ p.1 ∈ acc.map Prod.fst ∧ p.2.length = 2 * p.1) →
      (addPiChunk acc chunk).map Prod.fst = acc.map Prod.fst ∧
      (∀ p ∈ addPiChunk acc chunk, p.2.length = 2 * p.1) ∧
      (∀ E0 n, piLookupFPS (addPiChunk acc chunk) E0 n =
        piLookupFPS acc E0 n + piLookupFPS chunk E0 n) := by
  induction chunk with
  | nil =>
    intro acc _ hlen _
    refine ⟨rfl, hlen, fun E0 n => by unfold addPiChunk piLookupFPS; simp⟩
  | cons q rest ih =>
    intro acc hnd hlen hall
    rcases hall q (by simp) with ⟨hq1, hqmem, hqlen⟩
    rcases addPiEntry_spec q.1 q.2 hq1 hqlen acc hnd hlen hqmem with ⟨hm1, hl1, hlk1⟩
    have hnd1 : ((addPiEntry q.1 q.2 acc).map Prod.fst).Nodup := by rw [hm1]; exact hnd
    rcases ih (addPiEntry q.1 q.2 acc) hnd1 hl1 (fun p hp => by
      rcases hall p (List.mem_cons_of_mem _ hp) with ⟨h1, h2, h3⟩
      exact ⟨h1, by rw [hm1]; exact h2, h3⟩) with ⟨hm2, hl2, hlk2⟩
    refine ⟨by unfold addPiChunk; simp only [List.foldl_cons]; exact hm2.trans hm1,
      by unfold addPiChunk; simp only [List.foldl_cons]; exact hl2, ?_⟩
    intro E0 n
    unfold addPiChunk at hlk2 ⊢
    simp only [List.foldl_cons]
    rw [hlk2 E0 n, hlk1 E0 n]
    unfold piLookupFPS
    simp only [List.map_cons, List.sum_cons]
    ring

private lemma piLookupFPS_of_nodup :
    ∀ (xs : List (Nat × List Int)), (xs.map Prod.fst).Nodup →
      ∀ p ∈ xs, ∀ n, piLookupFPS xs p.1 n = periodicFPS p.2 n
  | [], _, _, hp, _ => by simp at hp
  | q :: rest, hnd, p, hp, n => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold piLookupFPS
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp only [↓reduceIte]
      have hrest0 : (rest.map (fun r => if r.1 = p.1 then periodicFPS r.2 n else 0)).sum = 0 :=
        List.sum_eq_zero fun x hx => by
          rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
          have hne : r.1 ≠ p.1 := fun h => hnd.1 (List.mem_map.mpr ⟨r, hr, h⟩)
          simp [hne]
      rw [hrest0, add_zero]
    · have hne : q.1 ≠ p.1 := fun h => hnd.1 (List.mem_map.mpr ⟨p, hp', h.symm⟩)
      simp only [hne, ↓reduceIte, zero_add]
      exact piLookupFPS_of_nodup rest hnd.2 p hp' n

private lemma sumRChunks_spec (Lparts : Nat) :
    ∀ (Rs : List (List Int)) (acc : List Int),
      acc.length = Lparts →
      (∀ Rc ∈ Rs, Rc.length = Lparts) →
      (Rs.foldl addList acc).length = Lparts ∧
      ∀ i < Lparts, (Rs.foldl addList acc).getD i 0 = acc.getD i 0 + (Rs.map (fun Rc => Rc.getD i 0)).sum
  | [], acc, hacc, _ => ⟨hacc, fun _ _ => by simp⟩
  | Rc :: rest, acc, hacc, hall => by
    have hRc : Rc.length = Lparts := hall Rc (by simp)
    have hadd_len : (addList acc Rc).length = Lparts := by rw [addList_length, hacc, hRc, Nat.max_self]
    rcases sumRChunks_spec Lparts rest (addList acc Rc) hadd_len
        (fun R' hR' => hall R' (List.mem_cons_of_mem _ hR')) with ⟨hlen, hget⟩
    refine ⟨hlen, fun i hi => ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [hget i hi]
    have hadd_i := congrFun (polyFPS_addList acc Rc) i
    unfold polyFPS addFPS at hadd_i
    dsimp only at hadd_i
    rw [hadd_i]; ring

private lemma checkMergePiR_spec {k J Lparts : Nat}
    {pi_chunks : List (List (Nat × List Int))} {R_chunks : List (List Int)}
    {pi_tot : List (Nat × List Int)} {R_tot : List Int}
    (hD : DChunkChain k J Lparts 0 (k / 2 + 1) [1] pi_chunks R_chunks)
    (hM : checkMergePiR k Lparts pi_chunks R_chunks pi_tot R_tot = true) :
    pi_tot.length = k + 1 ∧
    (∀ idx < k + 1, (pi_tot.getD idx (0, [])).1 = idx + 1) ∧
    (∀ idx < k + 1, ∀ n, J ≤ n →
      periodicFPS (pi_tot.getD idx (0, [])).2 n =
        div1Minus (2 * (idx + 1)) (marginNumFPS k (idx + 1)) n) ∧
    PrefixEq Lparts R_tot (marginRatio k) := by
  have hb0 : 2 * 0 ≤ k → PrefixEq ((k - 2 * 0) * 0 + 1) [1] (boxFPS (k - 2 * 0) 0) := by
    intro _
    rw [boxFPS_zero_right]
    refine ⟨rfl, fun i hi => ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  rcases DChunkChain_spec hD (le_refl _) hb0 with ⟨hmem_all, hpi_sum, hRlen_all, hR_sum⟩
  unfold checkMergePiR at hM
  simp only [Bool.and_eq_true, beq_iff_eq] at hM
  rcases hM with ⟨hpi_eq, hR_eq⟩
  -- Analyze mergePiChunks
  set init : List (Nat × List Int) :=
    (List.range (k + 1)).map (fun idx => (idx + 1, List.replicate (2 * (idx + 1)) 0))
  have hinit_fst : init.map Prod.fst = (List.range (k + 1)).map (· + 1) := by
    unfold init; rw [List.map_map]; rfl
  have hinit_nd : (init.map Prod.fst).Nodup := by
    rw [hinit_fst]; exact List.nodup_range.map (fun _ _ h => by omega)
  have hinit_len : ∀ p ∈ init, p.2.length = 2 * p.1 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨idx, _, rfl⟩
    simp
  have hinit_look : ∀ E0 n, piLookupFPS init E0 n = 0 := by
    intro E0 n
    unfold piLookupFPS init
    rw [List.map_map]
    exact List.sum_eq_zero fun x hx => by
      rcases List.mem_map.mp hx with ⟨idx, _, rfl⟩
      dsimp only [Function.comp_apply]
      split_ifs
      · exact periodicFPS_replicate_zero (by omega) n
      · rfl
  have hfold_pi : ∀ (pcs : List (List (Nat × List Int))) (acc : List (Nat × List Int)),
      acc.map Prod.fst = (List.range (k + 1)).map (· + 1) →
      (∀ p ∈ acc, p.2.length = 2 * p.1) →
      (∀ pc ∈ pcs, ∀ p ∈ pc, 1 ≤ p.1 ∧ p.1 ≤ k + 1 ∧ p.2.length = 2 * p.1) →
      (pcs.foldl addPiChunk acc).map Prod.fst = (List.range (k + 1)).map (· + 1) ∧
      (∀ p ∈ pcs.foldl addPiChunk acc, p.2.length = 2 * p.1) ∧
      (∀ E0 n, piLookupFPS (pcs.foldl addPiChunk acc) E0 n =
        piLookupFPS acc E0 n + (pcs.map (fun pc => piLookupFPS pc E0 n)).sum) := by
    intro pcs
    induction pcs with
    | nil =>
      intro acc hfst hlen _
      exact ⟨hfst, hlen, fun _ _ => by simp⟩
    | cons pc rest ih =>
      intro acc hfst hlen hall
      have hnd_a : (acc.map Prod.fst).Nodup := by
        rw [hfst]; exact List.nodup_range.map (fun _ _ h => by omega)
      rcases addPiChunk_spec pc acc hnd_a hlen (fun p hp => by
        rcases hall pc (by simp) p hp with ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, h3⟩
        rw [hfst, List.mem_map]
        exact ⟨p.1 - 1, List.mem_range.mpr (by omega), by omega⟩) with ⟨hm1, hl1, hlk1⟩
      rcases ih (addPiChunk acc pc) (hm1.trans hfst) hl1
          (fun pc' hpc' => hall pc' (List.mem_cons_of_mem _ hpc')) with ⟨hm2, hl2, hlk2⟩
      refine ⟨hm2, hl2, fun E0 n => ?_⟩
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [hlk2 E0 n, hlk1 E0 n]; ring
  rcases hfold_pi pi_chunks init hinit_fst hinit_len hmem_all with ⟨hpi_fst, _, hpi_look⟩
  rw [show pi_chunks.foldl addPiChunk init = pi_tot from hpi_eq] at hpi_fst hpi_look
  have hpi_len : pi_tot.length = k + 1 := by
    have := congrArg List.length hpi_fst
    simp at this; exact this
  have hpi_nd : (pi_tot.map Prod.fst).Nodup := by
    rw [hpi_fst]; exact List.nodup_range.map (fun _ _ h => by omega)
  have hpi_get_fst : ∀ idx < k + 1, (pi_tot.getD idx (0, [])).1 = idx + 1 := by
    intro idx hidx
    rw [getD_eq_getElem' (by omega)]
    have h1 : (pi_tot.map Prod.fst)[idx]'(by simp [hpi_len]; exact hidx) =
        ((List.range (k + 1)).map (· + 1))[idx]'(by simp; exact hidx) := by
      simp [hpi_fst]
    simpa using h1
  -- Analyze sumRChunks
  rcases sumRChunks_spec Lparts R_chunks (List.replicate Lparts 0) List.length_replicate hRlen_all with
    ⟨hR_len, hR_get⟩
  rw [show R_chunks.foldl addList (List.replicate Lparts 0) = R_tot from hR_eq] at hR_len hR_get
  refine ⟨hpi_len, hpi_get_fst, ?_, ?_⟩
  · intro idx hidx n hn
    have hmem : pi_tot[idx]'(by omega) ∈ pi_tot := List.getElem_mem (by omega)
    have hlook := piLookupFPS_of_nodup pi_tot hpi_nd (pi_tot[idx]'(by omega)) hmem n
    rw [← getD_eq_getElem' (by omega)] at hlook
    rw [hpi_get_fst idx hidx] at hlook
    rw [← hlook, hpi_look (idx + 1) n, hinit_look (idx + 1) n, zero_add,
      hpi_sum (idx + 1) (by omega) (by omega) n hn]
    simp only [Nat.sub_zero, Nat.zero_add]
    rw [← div1Minus_finset_sum]
    congr 1
    funext m
    exact sum_dStepBucketFPS_eq_marginNumFPS k (idx + 1) m
  · refine ⟨hR_len, fun i hi => ?_⟩
    rw [hR_get i hi]
    have h0 : (List.replicate Lparts (0 : Int)).getD i 0 = 0 := by
      rw [getD_eq_getElem_int (by simp; omega), List.getElem_replicate]
    rw [h0, zero_add, hR_sum i hi]
    simp only [Nat.sub_zero, Nat.zero_add]
    rw [marginRatio_eq_sum k i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [← div1Minus_finset_sum]
    congr 1
    funext m
    exact sum_dStepBucketFPS_eq_marginNumFPS k (idx + 1) m

/-- Periodic splitting check directly from already-folded `(E, pi_E)` entries. -/
def checkSplittingFromPi (base : List Nat) (K : Nat) (D_scale : Int) :
    List (Nat × List Int) → List (Nat × List Int) → Int → List Int → Option (Int × List Int)
  | [], [], accMin, accQ => some (accMin, accQ)
  | (E, piE) :: ps, (Ew, wE) :: ws, accMin, accQ =>
    if E != Ew || piE.length != 2 * E || wE.length != 2 * E || wE.isEmpty then none
    else
      let d0w := base.foldr cycMul1Minus wE
      let rem := subList (scaleList D_scale piE) d0w
      if checkPeriodicK K rem then
        checkSplittingFromPi base K D_scale ps ws (accMin + listMin wE) (addList accQ (repeatToLen K rem))
      else none
  | _, _, _, _ => none

private lemma checkSplittingFromPi_spec (base : List Nat) (K : Nat) (hK : 1 ≤ K) (D_scale : Int) :
    ∀ (ps ws : List (Nat × List Int)) (acc sumMin : Int) (accQ Q_per : List Int),
      accQ.length = K →
      checkSplittingFromPi base K D_scale ps ws acc accQ = some (sumMin, Q_per) →
      ps.length = ws.length ∧
      (∀ q ∈ ws, q.2 ≠ []) ∧
      Q_per.length = K ∧
      (∀ n : Nat, (∀ p ∈ ps, 1 ≤ p.1) → base.sum ≤ n →
        periodicFPS Q_per n = periodicFPS accQ n +
          ((ps.map (fun p => D_scale * periodicFPS p.2 n)).sum -
           (ws.map (fun q => base.foldr mul1Minus (periodicFPS q.2) n)).sum)) ∧
      (∀ n : Nat, sumMin - acc ≤ (ws.map (fun q => periodicFPS q.2 n)).sum)
  | [], [], acc, sumMin, accQ, Q_per, haccQ, h => by
    simp only [checkSplittingFromPi, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ hp => by simp at hp, haccQ, fun _ _ _ => by simp, fun _ => by simp⟩
  | [], _ :: _, _, _, _, _, _, h => by simp [checkSplittingFromPi] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [checkSplittingFromPi] at h
  | (E, piE) :: ps, (Ew, wE) :: ws, acc, sumMin, accQ, Q_per, haccQ, h => by
    unfold checkSplittingFromPi at h
    by_cases hbad : (E != Ew || piE.length != 2 * E || wE.length != 2 * E || wE.isEmpty) = true
    · simp only [hbad, ↓reduceIte] at h; cases h
    · simp only [hbad, ↓reduceIte] at h
      by_cases hper : checkPeriodicK K (subList (scaleList D_scale piE) (base.foldr cycMul1Minus wE)) = true
      · simp only [hper, ↓reduceIte] at h
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hbad
        rcases hbad with ⟨⟨⟨hEEw, hpilen⟩, hwlen⟩, hwne_b⟩
        subst hEEw
        have hwne : wE ≠ [] := by cases wE <;> simp_all
        set rem := subList (scaleList D_scale piE) (base.foldr cycMul1Minus wE)
        have haccQ' : (addList accQ (repeatToLen K rem)).length = K := by
          rw [addList_length, haccQ, repeatToLen_length, Nat.max_self]
        have hrec := checkSplittingFromPi_spec base K hK D_scale ps ws (acc + listMin wE) sumMin
          (addList accQ (repeatToLen K rem)) Q_per haccQ' h
        refine ⟨by simp [hrec.1], ?_, hrec.2.2.1, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hwne
          · exact hrec.2.1 q hq'
        · intro n hall hn
          have hE1 : 1 ≤ E := hall (E, piE) (by simp)
          have hpi_ne : piE ≠ [] := by intro hem; rw [hem] at hpilen; simp at hpilen; omega
          have hd0_len : (base.foldr cycMul1Minus wE).length = 2 * E := by
            clear * - hwlen
            induction base with
            | nil => exact hwlen
            | cons a T ih => simp only [List.foldr_cons, cycMul1Minus_length, ih]
          have hd0_ne : base.foldr cycMul1Minus wE ≠ [] := by
            intro hem; rw [hem] at hd0_len; simp at hd0_len; omega
          have hrem_len : rem.length = 2 * E := by
            rw [subList_length, scaleList_length, hpilen, hd0_len, Nat.max_self]
          have hrem_ne : rem ≠ [] := by
            intro hem; rw [hem] at hrem_len; simp at hrem_len; omega
          have hrem_eq : D_scale * periodicFPS piE n -
              base.foldr mul1Minus (periodicFPS wE) n = periodicFPS rem n := by
            rw [foldr_mul1Minus_periodicFPS base hwne hn,
              periodicFPS_eq hpi_ne, periodicFPS_eq hd0_ne, periodicFPS_eq hrem_ne,
              hpilen, hd0_len, hrem_len]
            have hs := congrFun (polyFPS_subList (scaleList D_scale piE)
              (base.foldr cycMul1Minus wE)) (n % (2 * E))
            have hsc := congrFun (polyFPS_scaleList D_scale piE) (n % (2 * E))
            unfold polyFPS subFPS at hs
            unfold polyFPS scaleFPS at hsc
            dsimp only at hs hsc
            rw [hs, hsc]
          have hrec_q := hrec.2.2.2.1 n (fun p hp => hall p (List.mem_cons_of_mem _ hp)) hn
          rw [periodicFPS_addList_eq hK haccQ (repeatToLen_length K rem),
            periodicFPS_repeatToLen_K hK hrem_ne hper] at hrec_q
          simp only [List.map_cons, List.sum_cons]
          linarith
        · intro n
          simp only [List.map_cons, List.sum_cons]
          have hmin_le : listMin wE ≤ periodicFPS wE n := by
            rw [periodicFPS_eq hwne]
            exact listMin_le_getD hwne (Nat.mod_lt n (List.length_pos_of_ne_nil hwne))
          have hrest := hrec.2.2.2.2 n
          linarith
      · simp only [hper, ↓reduceIte] at h; cases h

/-- Verify Stage 0 + Stage 1 (periodic splitting + Newton block differences + `G_short`/`Z0`)
directly from pre-merged `(pi_tot, R_tot)`. -/
def checkStage1FromPiR (c : BandCert) (pi_tot : List (Nat × List Int)) (R_tot : List Int)
    (G_out : List Int) (Z0_out : Nat) : Bool :=
  if !(2 ≤ c.k && c.k % 2 == 0 && 3 ≤ c.u && c.u % 2 == 1 && 1 ≤ c.K && 0 < c.D_scale && 0 ≤ c.A) then false
  else if !(nodupB c.base && c.base.all (fun a => a % 2 == 1 && decide (a < c.u) && c.K % a == 0)) then false
  else
    match checkSplittingFromPi c.base c.K c.D_scale pi_tot c.w_int 0 (List.replicate c.K 0) with
    | none => false
    | some (sumMin, Q_per) =>
      if !(c.minW ≤ sumMin) then false
      else
        let degD := c.base.sum
        let ns := max c.J degD
        let p := c.base.length
        let Zb := ns + c.K * c.j0
        let parts := (oddLtList c.u).filter (fun a => !(a ∈ c.base))
        match splitLast parts with
        | none => false
        | some (_, lastA) =>
          let Lparts := max Zb (max (c.WA + lastA) (c.Dlim + 1))
          if !(R_tot.length == Lparts) then false
          else
            let G_short := c.base.foldr div1MinusList R_tot
            let s := ns - degD
            let G_init := (G_short.drop s).take degD
            let W_init := evalWSlice c.w_int s degD
            let H_init := subList (scaleList c.D_scale G_init) W_init
            let P_init := c.base.foldr mul1MinusList H_init
            let tailLen := c.K * (c.j0 + p + 1)
            let P_tail := repeatToLen tailLen (rotateLeft ns Q_per)
            let P_sh := P_init ++ P_tail
            let H_sh_all := c.base.foldr div1MinusList P_sh
            let hSlice := H_sh_all.drop (degD + c.K * c.j0)
            let blocks := takeBlocks c.K (p + 1) hSlice
            if !checkBlockDiffs p c.minW blocks then false
            else
              let Z0 := lastNegPlusOne (G_short.take Zb)
              G_short == G_out && Z0 == Z0_out

private lemma stage1_sound_from_piR {c : BandCert} {Lparts : Nat}
    {pi_tot : List (Nat × List Int)} {R_tot G_out : List Int} {Z0_out : Nat}
    (hpi_len : pi_tot.length = c.k + 1)
    (hpi_fst : ∀ idx < c.k + 1, (pi_tot.getD idx (0, [])).1 = idx + 1)
    (hpi_per : ∀ idx < c.k + 1, ∀ n, c.J ≤ n →
      periodicFPS (pi_tot.getD idx (0, [])).2 n =
        div1Minus (2 * (idx + 1)) (marginNumFPS c.k (idx + 1)) n)
    (hR_pref : PrefixEq Lparts R_tot (marginRatio c.k))
    (hS1 : checkStage1FromPiR c pi_tot R_tot G_out Z0_out = true) :
    2 ≤ c.k ∧ c.k % 2 = 0 ∧ 3 ≤ c.u ∧ c.u % 2 = 1 ∧ 0 ≤ c.A ∧
    c.base.Nodup ∧ (∀ a ∈ c.base, a % 2 = 1 ∧ a < c.u) ∧
    PrefixEq Lparts G_out (c.base.foldr div1Minus (marginRatio c.k)) ∧
    Z0_out ≤ Lparts ∧
    (∀ n, Z0_out ≤ n → 0 ≤ (c.base.foldr div1Minus (marginRatio c.k)) n) := by
  unfold checkStage1FromPiR at hS1
  rcases of_if_not_false hS1 with ⟨hpar, hS1⟩
  rcases of_if_not_false hS1 with ⟨hbase, hS1⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpar hbase
  rcases hpar with ⟨⟨⟨⟨⟨⟨hk2, hkeven⟩, hu3⟩, huodd⟩, hK1⟩, hDpos⟩, hAnn⟩
  rcases hbase with ⟨hbase_nd_b, hbase_all⟩
  have hbase_nd : c.base.Nodup := nodup_of_nodupB hbase_nd_b
  have hbase_props : ∀ a ∈ c.base, a % 2 = 1 ∧ a < c.u ∧ a ∣ c.K := fun a ha => by
    have h := List.all_eq_true.mp hbase_all a ha
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, Nat.dvd_of_mod_eq_zero h.2⟩
  dsimp only at hS1
  cases hsp : checkSplittingFromPi c.base c.K c.D_scale pi_tot c.w_int 0 (List.replicate c.K 0) with
  | none => rw [hsp] at hS1; cases hS1
  | some spQ =>
    rcases spQ with ⟨sumMin, Q_per⟩
    rw [hsp] at hS1
    rcases of_if_not_false hS1 with ⟨hminW, hS1⟩
    simp only [decide_eq_true_eq] at hminW
    rcases checkSplittingFromPi_spec c.base c.K hK1 c.D_scale pi_tot c.w_int 0
        sumMin (List.replicate c.K 0) Q_per List.length_replicate hsp with
      ⟨_, hws_ne, hQ_len, hsplit_Q, hW_lb⟩
    set degD := c.base.sum
    set ns := max c.J degD
    set p := c.base.length
    set Zb := ns + c.K * c.j0
    set parts := (oddLtList c.u).filter (fun a => !(a ∈ c.base))
    try dsimp only at hS1
    cases hsl : splitLast parts with
    | none => rw [hsl] at hS1; cases hS1
    | some sp =>
      rcases sp with ⟨initParts, lastA⟩
      rw [hsl] at hS1
      set Lparts' := max Zb (max (c.WA + lastA) (c.Dlim + 1))
      rcases of_if_not_false hS1 with ⟨hRlen_b, hS1⟩
      have hLparts_eq : Lparts = Lparts' := by
        have h1 : R_tot.length = Lparts' := eq_of_beq hRlen_b
        rw [← hR_pref.1, h1]
      subst hLparts_eq
      set G_short := c.base.foldr div1MinusList R_tot
      set s := ns - degD
      set G_init := (G_short.drop s).take degD
      set W_init := evalWSlice c.w_int s degD
      set H_init := subList (scaleList c.D_scale G_init) W_init
      set P_init := c.base.foldr mul1MinusList H_init
      set tailLen := c.K * (c.j0 + p + 1)
      set P_tail := repeatToLen tailLen (rotateLeft ns Q_per)
      set P_sh := P_init ++ P_tail
      set H_sh_all := c.base.foldr div1MinusList P_sh
      set hSlice := H_sh_all.drop (degD + c.K * c.j0)
      set blocks := takeBlocks c.K (p + 1) hSlice
      set blockLen := c.K * (p + 1)
      rcases of_if_not_false hS1 with ⟨hbd_true, hS1⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hS1
      rcases hS1 with ⟨hG_eq, hZ0_eq⟩
      set R : FPS := marginRatio c.k
      set G : FPS := c.base.foldr div1Minus R
      set W : FPS := fun n => (c.w_int.map (fun q => periodicFPS q.2 n)).sum
      set H : FPS := fun n => c.D_scale * G n - W n
      set H_sh : FPS := fun u => H (s + u)
      have hbase_pos : ∀ a ∈ c.base, 1 ≤ a := fun a ha => by have := (hbase_props a ha).1; omega
      have hG_pref : PrefixEq Lparts' G_short G :=
        prefixEq_foldr_div1MinusList c.base hbase_pos hR_pref
      have hD0G : c.base.foldr mul1Minus G = R := foldr_mul1Minus_div1Minus c.base R hbase_pos
      have hD0H_eq : ∀ n, c.J ≤ n → c.base.foldr mul1Minus H n =
          (pi_tot.map (fun q => c.D_scale * periodicFPS q.2 n)).sum -
          (c.w_int.map (fun q => c.base.foldr mul1Minus (periodicFPS q.2) n)).sum := by
        intro n hnJ
        have hHdef : H = subFPS (scaleFPS c.D_scale G) W := rfl
        rw [hHdef, foldr_mul1Minus_sub, foldr_mul1Minus_scale, hD0G]
        unfold subFPS scaleFPS
        congr 1
        · unfold R
          rw [marginRatio_eq_sum c.k n, Finset.mul_sum, sum_range_eq_list_sum]
          symm
          congr 1
          apply List.ext_getElem (by simp [hpi_len])
          intro idx hi1 hi2
          simp only [List.getElem_map, List.getElem_range]
          have hidx' : idx < c.k + 1 := by simp [hpi_len] at hi1; exact hi1
          have hp := hpi_per idx hidx' n hnJ
          rw [getD_eq_getElem' (by omega)] at hp
          rw [hp]
        · have hW_sum : ∀ (ws : List (Nat × List Int)),
              c.base.foldr mul1Minus (fun m => (ws.map (fun q => periodicFPS q.2 m)).sum) n =
              (ws.map (fun q => c.base.foldr mul1Minus (periodicFPS q.2) n)).sum := by
            intro ws
            induction ws with
            | nil =>
              simp only [List.map_nil, List.sum_nil]
              have hz := congrFun (foldr_mul1Minus_finset_sum c.base (∅ : Finset Nat) (fun _ _ => 0)) n
              simpa using hz
            | cons q rest ih =>
              simp only [List.map_cons, List.sum_cons]
              have hadd : (fun m => periodicFPS q.2 m + (rest.map (fun q' => periodicFPS q'.2 m)).sum) =
                  addFPS (periodicFPS q.2) (fun m => (rest.map (fun q' => periodicFPS q'.2 m)).sum) := rfl
              have hfold_add : ∀ (S : List Nat) (f₁ f₂ : FPS),
                  S.foldr mul1Minus (addFPS f₁ f₂) =
                    addFPS (S.foldr mul1Minus f₁) (S.foldr mul1Minus f₂) := by
                intro S f₁ f₂; induction S with
                | nil => rfl
                | cons a T ihT => simp only [List.foldr_cons, ihT, mul1Minus_add]
              rw [hadd, hfold_add]
              unfold addFPS
              rw [ih]
          exact hW_sum c.w_int
      have hps_pos : ∀ q ∈ pi_tot, 1 ≤ q.1 := fun q hq => by
        rw [List.mem_iff_getElem] at hq
        rcases hq with ⟨idx, hidx, rfl⟩
        have hidx' : idx < c.k + 1 := by omega
        have hf := hpi_fst idx hidx'
        rw [getD_eq_getElem' hidx] at hf; omega
      have hD0H_Q : ∀ n, ns ≤ n → c.base.foldr mul1Minus H n = periodicFPS Q_per n := by
        intro n hn
        have hq := hsplit_Q n hps_pos (le_trans (le_max_right c.J degD) hn)
        rw [periodicFPS_replicate_zero hK1, zero_add] at hq
        rw [hD0H_eq n (le_trans (le_max_left c.J degD) hn), hq]
      have hQ_ne : Q_per ≠ [] := by intro h; rw [h] at hQ_len; simp at hQ_len; omega
      have hD0H_per : ∀ n, ns ≤ n → diffK c.K (c.base.foldr mul1Minus H) n = 0 := by
        intro n hn
        unfold diffK
        rw [hD0H_Q (n + c.K) (by omega), hD0H_Q n hn, periodicFPS_eq hQ_ne, periodicFPS_eq hQ_ne,
          hQ_len, Nat.add_mod_right, sub_self]
      have hH_diff_zero : ∀ n, ns ≤ n → diffKIter c.K (p + 1) H n = 0 :=
        diffKIter_foldr_mul1Minus_eq_zero c.base
          (fun a ha => ⟨by have := (hbase_props a ha).1; omega, (hbase_props a ha).2.2⟩)
          hD0H_per
      have hdegD_le_ns : degD ≤ ns := le_max_right _ _
      have hs_add : s + degD = ns := Nat.sub_add_cancel hdegD_le_ns
      have hZb_le_Lparts : Zb ≤ Lparts' := le_max_left _ _
      have hns_le_Lparts : ns ≤ Lparts' := by
        have h1 : ns ≤ Zb := by unfold Zb; omega
        omega
      have hG_init_pref : PrefixEq degD G_init (fun u => G (s + u)) := by
        refine ⟨by rw [List.length_take, List.length_drop, hG_pref.1]; omega, fun u hu => ?_⟩
        have hu1 : u < G_init.length := by rw [List.length_take, List.length_drop, hG_pref.1]; omega
        rw [getD_eq_getElem_int hu1, List.getElem_take, List.getElem_drop,
          ← getD_eq_getElem_int (by rw [hG_pref.1]; omega)]
        exact hG_pref.2 (s + u) (by omega)
      have hW_init_pref : PrefixEq degD W_init (fun u => W (s + u)) :=
        evalWSlice_spec c.w_int s degD hws_ne
      have hH_init_pref : PrefixEq degD H_init H_sh := by
        refine ⟨by rw [subList_length, scaleList_length, hG_init_pref.1, hW_init_pref.1, Nat.max_self],
          fun u hu => ?_⟩
        have hsub := congrFun (polyFPS_subList (scaleList c.D_scale G_init) W_init) u
        have hsc := congrFun (polyFPS_scaleList c.D_scale G_init) u
        unfold polyFPS subFPS at hsub
        unfold polyFPS scaleFPS at hsc
        dsimp only at hsub hsc
        rw [hsub, hsc, hG_init_pref.2 u hu, hW_init_pref.2 u hu]
      have hP_init_pref : PrefixEq degD P_init (c.base.foldr mul1Minus H_sh) :=
        prefixEq_foldr_mul1MinusList c.base hbase_pos hH_init_pref
      have hrot_ne : rotateLeft ns Q_per ≠ [] := by
        intro h; have := rotateLeft_length ns Q_per; rw [h] at this
        exact hQ_ne (List.eq_nil_of_length_eq_zero this.symm)
      have hP_tail_len : P_tail.length = tailLen := repeatToLen_length tailLen _
      have hP_tail_get : ∀ u < tailLen, P_tail.getD u 0 = c.base.foldr mul1Minus H_sh (degD + u) := by
        intro u hu
        rw [getD_repeatToLen hrot_ne tailLen hu, rotateLeft_length,
          getD_rotateLeft hQ_ne (Nat.mod_lt u (by omega)), hQ_len]
        rw [foldr_mul1Minus_shift c.base s H (by omega), show s + (degD + u) = ns + u by omega,
          hD0H_Q (ns + u) (by omega), periodicFPS_eq hQ_ne, hQ_len]
        congr 1
        simp [Nat.add_mod, Nat.add_comm]
      have hP_sh_pref : PrefixEq (degD + tailLen) P_sh (c.base.foldr mul1Minus H_sh) := by
        refine ⟨by rw [List.length_append, hP_init_pref.1, hP_tail_len], fun t ht => ?_⟩
        rw [getD_eq_getElem_int (by rw [List.length_append, hP_init_pref.1, hP_tail_len]; exact ht)]
        by_cases htd : t < degD
        · rw [List.getElem_append_left (by rw [hP_init_pref.1]; exact htd),
            ← getD_eq_getElem_int (by rw [hP_init_pref.1]; exact htd)]
          exact hP_init_pref.2 t htd
        · have hge : P_init.length ≤ t := by rw [hP_init_pref.1]; omega
          have hlt_t : t - P_init.length < P_tail.length := by rw [hP_init_pref.1, hP_tail_len]; omega
          rw [List.getElem_append_right hge, ← getD_eq_getElem_int hlt_t, hP_init_pref.1,
            hP_tail_get (t - degD) (by omega), show degD + (t - degD) = t by omega]
      have hH_sh_all_pref : PrefixEq (degD + tailLen) H_sh_all H_sh := by
        have h := prefixEq_foldr_div1MinusList c.base hbase_pos hP_sh_pref
        rwa [foldr_div1Minus_mul1Minus c.base H_sh hbase_pos] at h
      have htail_eq : tailLen = c.K * c.j0 + blockLen := by unfold tailLen blockLen; ring
      have hhSlice_len : hSlice.length = blockLen := by
        rw [List.length_drop, hH_sh_all_pref.1, htail_eq]; omega
      have hhSlice_get : ∀ t < blockLen, hSlice.getD t 0 = H (Zb + t) := by
        intro t ht
        have ht1 : t < hSlice.length := by omega
        rw [getD_eq_getElem_int ht1, List.getElem_drop,
          ← getD_eq_getElem_int (by rw [hH_sh_all_pref.1, htail_eq]; omega),
          hH_sh_all_pref.2 (degD + c.K * c.j0 + t) (by rw [htail_eq]; omega)]
        unfold H_sh Zb
        congr 1; omega
      have hblocks_len : blocks.length = p + 1 := takeBlocks_length c.K (p + 1) hSlice
      have hblocks_blen : ∀ j < blocks.length, (blocks.getD j []).length = c.K := by
        intro j hj
        rw [hblocks_len] at hj
        have hstep : ∀ (m : Nat) (xs : List Int) (j : Nat), j < m → m * c.K ≤ xs.length →
            ((takeBlocks c.K m xs).getD j []).length = c.K := by
          intro m; induction m with
          | zero => intro _ _ hj; omega
          | succ m ih =>
            intro xs j hj hlen
            cases j with
            | zero =>
              simp only [takeBlocks, List.getD_cons_zero, List.length_take]
              have : c.K ≤ (m + 1) * c.K := Nat.le_mul_of_pos_left c.K (Nat.succ_pos m)
              omega
            | succ j =>
              simp only [takeBlocks, List.getD_cons_succ]
              exact ih (xs.drop c.K) j (by omega) (by
                rw [List.length_drop]
                have hmul : (m + 1) * c.K = m * c.K + c.K := by ring
                omega)
        exact hstep (p + 1) hSlice j hj (by rw [hhSlice_len]; unfold blockLen; ring_nf; exact le_refl _)
      have hblocks_get : ∀ j < blocks.length, ∀ r < c.K,
          (blocks.getD j []).getD r 0 = diffKIter c.K 0 H (Zb + c.K * j + r) := by
        intro j hj r hr
        rw [hblocks_len] at hj
        have hlt : j * c.K + r < hSlice.length := by
          rw [hhSlice_len]; unfold blockLen
          have : j * c.K + c.K ≤ (p + 1) * c.K := by
            have : j + 1 ≤ p + 1 := by omega
            have hmul := Nat.mul_le_mul_right c.K this
            simpa [Nat.succ_mul] using hmul
          nlinarith
        rw [getD_takeBlocks c.K (p + 1) hSlice j r hj hr hlt,
          hhSlice_get (j * c.K + r) (by omega)]
        simp only [diffKIter]
        congr 1; ring
      change checkBlockDiffs p c.minW blocks = true at hbd_true
      unfold checkBlockDiffs at hbd_true
      cases hbl : blocks with
      | nil => rw [hbl] at hblocks_len; simp at hblocks_len
      | cons b0 brest =>
        rw [hbl] at hbd_true
        rcases of_if_not_false hbd_true with ⟨hb0_true, hbd_true⟩
        have hb0_ge : ∀ r < c.K, 0 ≤ H (Zb + r) + c.minW := fun r hr => by
          have hb0_len : b0.length = c.K := by
            have := hblocks_blen 0 (by rw [hblocks_len]; omega)
            rw [hbl] at this; exact this
          have hmem := List.getElem_mem (by omega : r < b0.length)
          have hge : 0 ≤ b0[r] + c.minW := by
            simpa using List.all_eq_true.mp hb0_true b0[r] hmem
          have hget0 := hblocks_get 0 (by rw [hblocks_len]; omega) r hr
          rw [hbl] at hget0
          simp only [List.getD_cons_zero, diffKIter, Nat.mul_zero, Nat.add_zero] at hget0
          rw [getD_eq_getElem_int (by omega)] at hget0
          linarith
        have hdiffs_ge := checkBlockDiffs_go_spec c.K p 0 H Zb (b0 :: brest)
          (by rw [← hbl, hblocks_len]) (by rw [← hbl]; exact hblocks_blen)
          (by rw [← hbl]; exact hblocks_get) hbd_true
        have hG_ge_Zb : ∀ n, Zb ≤ n → 0 ≤ G n := by
          intro n hn
          set r := (n - Zb) % c.K
          set j := (n - Zb) / c.K
          have hr : r < c.K := Nat.mod_lt _ (by omega)
          have hn_eq : n = Zb + r + c.K * j := by
            have := Nat.div_add_mod (n - Zb) c.K
            dsimp only [r, j]; omega
          have hnewt : H (Zb + r + c.K * 0) ≤ H (Zb + r + c.K * j) := by
            refine newton_ge_zero_val p (fun t => H (Zb + r + c.K * t)) ?_ ?_ j
            · intro t
              rw [diff1Iter_eq_diffKIter]
              exact hH_diff_zero (Zb + r + c.K * t) (by unfold Zb; omega)
            · intro m hm1 hm2
              rw [diff1Iter_eq_diffKIter, Nat.mul_zero, Nat.add_zero]
              simpa using hdiffs_ge m hm1 hm2 r hr
          simp only [Nat.mul_zero, Nat.add_zero] at hnewt
          have hH_lb : -c.minW ≤ H n := by
            rw [hn_eq]; have := hb0_ge r hr; linarith
          have hW_n : c.minW ≤ W n := by
            have h1 := hW_lb n; linarith
          have hDG : 0 ≤ c.D_scale * G n := by
            unfold H at hH_lb; linarith
          nlinarith
        set Z0 := lastNegPlusOne (G_short.take Zb)
        have hZ0_spec := lastNegPlusOne_spec (G_short.take Zb)
        have hZ0_len : (G_short.take Zb).length = Zb := by
          rw [List.length_take, hG_pref.1]; omega
        have hZ0_le : Z0 ≤ Zb := by rw [hZ0_len] at hZ0_spec; exact hZ0_spec.1
        have hG_ge_Z0 : ∀ n, Z0 ≤ n → 0 ≤ G n := by
          intro n hn
          by_cases hlt : n < Zb
          · have h1 := hZ0_spec.2 n hn (by omega)
            rw [(prefixEq_take hG_pref hZb_le_Lparts).2 n hlt] at h1
            exact h1
          · exact hG_ge_Zb n (by omega)
        subst hG_eq; subst hZ0_eq
        exact ⟨hk2, hkeven, hu3, huodd, hAnn, hbase_nd,
          fun a ha => ⟨(hbase_props a ha).1, (hbase_props a ha).2.1⟩,
          hG_pref, le_trans hZ0_le hZb_le_Lparts, hG_ge_Z0⟩

/-- Pure-boolean verifier for one slice of the monotone `initParts` loop. -/
def checkPartsSlice (ps : List Nat) (cur_in : List Int) (Z_in : Nat)
    (cur_out : List Int) (Z_out : Nat) : Bool :=
  match runInitParts ps cur_in Z_in with
  | none => false
  | some (res, Z') => res == cur_out && Z' == Z_out

/-- Inductive chain of separately kernel-verified slices of `initParts`. -/
inductive PartsChain : List Nat → List Int → Nat → List Int → Nat → Prop
  | nil (cur : List Int) (Z : Nat) : PartsChain [] cur Z cur Z
  | single {ps : List Nat} {cur0 cur1 : List Int} {Z0 Z1 : Nat} :
      checkPartsSlice ps cur0 Z0 cur1 Z1 = true →
      PartsChain ps cur0 Z0 cur1 Z1
  | append {ps1 ps2 : List Nat} {cur0 cur1 cur2 : List Int} {Z0 Z1 Z2 : Nat} :
      checkPartsSlice ps1 cur0 Z0 cur1 Z1 = true →
      PartsChain ps2 cur1 Z1 cur2 Z2 →
      PartsChain (ps1 ++ ps2) cur0 Z0 cur2 Z2

private lemma PartsChain_spec (L : Nat) {ps : List Nat} {cur0 cur_end : List Int} {Z0 Z_end : Nat}
    (hchain : PartsChain ps cur0 Z0 cur_end Z_end) :
    ∀ (f : FPS),
      (∀ a ∈ ps, 1 ≤ a) →
      PrefixEq L cur0 f →
      Z0 ≤ L →
      (∀ n, Z0 ≤ n → 0 ≤ f n) →
      PrefixEq L cur_end (ps.foldl (fun g a => div1Minus a g) f) ∧
        Z_end ≤ L ∧
        ∀ n, Z_end ≤ n → 0 ≤ (ps.foldl (fun g a => div1Minus a g) f) n := by
  induction hchain with
  | nil cur Z =>
    intro f _ hcur hZL hf
    exact ⟨hcur, hZL, hf⟩
  | single hck =>
    intro f hall hcur hZL hf
    unfold checkPartsSlice at hck
    cases hr : runInitParts _ _ _ with
    | none => rw [hr] at hck; cases hck
    | some rp =>
      rcases rp with ⟨res, Z'⟩
      rw [hr] at hck
      simp only [Bool.and_eq_true, beq_iff_eq] at hck
      rcases hck with ⟨rfl, rfl⟩
      exact runInitParts_spec L _ _ res _ Z' f hall hcur hZL hf hr
  | @append ps1 ps2 cur0 cur1 cur2 Z0 Z1 Z2 hck _ ih =>
    intro f hall hcur hZL hf
    unfold checkPartsSlice at hck
    cases hr : runInitParts ps1 cur0 Z0 with
    | none => rw [hr] at hck; cases hck
    | some rp =>
      rcases rp with ⟨res, Z'⟩
      rw [hr] at hck
      simp only [Bool.and_eq_true, beq_iff_eq] at hck
      rcases hck with ⟨rfl, rfl⟩
      have hall1 : ∀ a ∈ ps1, 1 ≤ a := fun a ha => hall a (List.mem_append_left _ ha)
      have hall2 : ∀ a ∈ ps2, 1 ≤ a := fun a ha => hall a (List.mem_append_right _ ha)
      rcases runInitParts_spec L ps1 cur0 res Z0 Z' f hall1 hcur hZL hf hr with
        ⟨hcur1, hZ1, hf1⟩
      rw [List.foldl_append]
      exact ih (ps1.foldl (fun g a => div1Minus a g) f) hall2 hcur1 hZ1 hf1

/-- Verify Stage 2 final `lastA`, Stage 3 transfer, and Stage 4 exact prefix `D[0..Dlim]`. -/
def checkFinalFromPrev (c : BandCert) (initParts_exp : List Nat) (lastA : Nat)
    (prevList : List Int) (Zprev : Nat) : Bool :=
  let parts := (oddLtList c.u).filter (fun a => !(a ∈ c.base))
  match splitLast parts with
  | none => false
  | some (initParts, lastA') =>
    if !(initParts == initParts_exp && lastA' == lastA) then false
    else
      let F_list := div1MinusList lastA prevList
      if !(Zprev ≤ c.WA && c.TA ≤ c.WA && c.WA + lastA ≤ F_list.length && c.Dlim + 1 ≤ c.TA) then false
      else if !((F_list.drop c.WA).take lastA).all (fun x => decide (c.A ≤ x)) then false
      else if !((F_list.drop c.TA).take (c.WA - c.TA)).all (fun x => decide (c.A ≤ x)) then false
      else if !((F_list.drop (c.Dlim + 1)).take (c.TA - (c.Dlim + 1))).all (fun x => decide (0 ≤ x)) then false
      else
        let fPref := F_list.take (c.Dlim + 1)
        let (okOdd, minNeg, sumNeg) := scanFPrefix 0 fPref
        if !(okOdd && sumNeg ≤ c.A) then false
        else
          let okTrans :=
            if sumNeg == 0 then true
            else if minNeg + c.u < c.TA then
              checkEvenOffsetsGe c.A ((F_list.drop (minNeg + c.u)).take (c.TA - (minNeg + c.u)))
            else true
          if !okTrans then false
          else
            let cm := cmax c.k
            if !(cm < 3 || c.k + cm ≤ c.Dlim) then false
            else
              let tailOdds := oddRange c.u c.Dlim
              let D_list := tailOdds.foldr div1MinusList fPref
              checkDPrefix c.k cm 0 D_list

private lemma final_sound_from_prev {c : BandCert} {Lparts : Nat}
    {initParts_exp : List Nat} {lastA : Nat}
    {prevList : List Int} {Zprev : Nat}
    (hk2 : 2 ≤ c.k) (hu3 : 3 ≤ c.u) (huodd : c.u % 2 = 1) (hAnn : 0 ≤ c.A)
    (hbase_nd : c.base.Nodup) (hbase_props : ∀ a ∈ c.base, a % 2 = 1 ∧ a < c.u)
    (hprev_pref : PrefixEq Lparts prevList
      (initParts_exp.foldl (fun g a => div1Minus a g) (c.base.foldr div1Minus (marginRatio c.k))))
    (hprev_ge : ∀ n, Zprev ≤ n →
      0 ≤ (initParts_exp.foldl (fun g a => div1Minus a g) (c.base.foldr div1Minus (marginRatio c.k))) n)
    (hF : checkFinalFromPrev c initParts_exp lastA prevList Zprev = true) :
    ∀ n : Nat, n ≠ c.k + 1 →
      (b c.k n < b (c.k + 1) n ↔ c.k + 3 ≤ n ∧ n ≤ c.k + cmax c.k ∧ (n - c.k) % 2 = 1) := by
  unfold checkFinalFromPrev at hF
  dsimp only at hF
  set parts := (oddLtList c.u).filter (fun a => !(a ∈ c.base))
  cases hsl : splitLast parts with
  | none => rw [hsl] at hF; cases hF
  | some sp =>
    rcases sp with ⟨initParts, lastA'⟩
    rw [hsl] at hF
    dsimp only at hF
    rcases of_if_not_false hF with ⟨hmatch, hF1⟩
    clear hF
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨rfl, hlast_eq⟩
    rw [hlast_eq] at hsl
    have hparts_eq : parts = initParts ++ [lastA] := splitLast_spec hsl
    have hparts_odd : ∀ a ∈ parts, 1 ≤ a ∧ a % 2 = 1 ∧ a < c.u ∧ a ∉ c.base := by
      intro a ha
      simp only [parts, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
        mem_oddLtList huodd] at ha
      exact ⟨by omega, ha.1.1, ha.1.2, ha.2⟩
    have hlastA_pos : 1 ≤ lastA := (hparts_odd lastA (by rw [hparts_eq]; simp)).1
    set R : FPS := marginRatio c.k
    set G : FPS := c.base.foldr div1Minus R
    set Fprev : FPS := initParts.foldl (fun g a => div1Minus a g) G
    set F : FPS := div1Minus lastA Fprev
    set F_list := div1MinusList lastA prevList
    have hF_pref : PrefixEq Lparts F_list F := prefixEq_div1MinusList hlastA_pos hprev_pref
    have hF := hF1
    try dsimp only at hF
    rcases of_if_not_false hF with ⟨hbounds, hF⟩
    rcases of_if_not_false hF with ⟨hwinWA_t, hF⟩
    rcases of_if_not_false hF with ⟨hwinTA_t, hF⟩
    rcases of_if_not_false hF with ⟨hwinDlim_t, hF⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
    rcases hbounds with ⟨⟨⟨hZprev_WA, hTA_WA⟩, hWA_len⟩, hDlim_TA⟩
    have hF_len : F_list.length = Lparts := hF_pref.1
    have hWA_le : c.WA + lastA ≤ Lparts := by rw [← hF_len]; exact hWA_len
    have hF_ge_WA : ∀ n, c.WA ≤ n → c.A ≤ F n :=
      div1Minus_ge_of_window hlastA_pos hprev_ge hZprev_WA (fun n hn1 hn2 => by
        set i := n - c.WA
        have hi_len : i < ((F_list.drop c.WA).take lastA).length := by
          rw [List.length_take, List.length_drop, hF_len]; omega
        have hmem := List.getElem_mem hi_len
        have hge : c.A ≤ ((F_list.drop c.WA).take lastA)[i] := by
          simpa using List.all_eq_true.mp hwinWA_t _ hmem
        rw [List.getElem_take, List.getElem_drop,
          ← getD_eq_getElem_int (by rw [hF_len]; omega),
          show c.WA + i = n by omega,
          hF_pref.2 n (by omega)] at hge
        exact hge)
    have hF_ge_TA : ∀ n, c.TA ≤ n → c.A ≤ F n := by
      intro n hn
      by_cases hlt : n < c.WA
      · set i := n - c.TA
        have hi_len : i < ((F_list.drop c.TA).take (c.WA - c.TA)).length := by
          rw [List.length_take, List.length_drop, hF_len]; omega
        have hmem := List.getElem_mem hi_len
        have hge : c.A ≤ ((F_list.drop c.TA).take (c.WA - c.TA))[i] := by
          simpa using List.all_eq_true.mp hwinTA_t _ hmem
        rw [List.getElem_take, List.getElem_drop,
          ← getD_eq_getElem_int (by rw [hF_len]; omega),
          show c.TA + i = n by omega,
          hF_pref.2 n (by omega)] at hge
        exact hge
      · exact hF_ge_WA n (by omega)
    have hF_hi : ∀ n, c.Dlim < n → 0 ≤ F n := by
      intro n hn
      by_cases hlt : n < c.TA
      · set i := n - (c.Dlim + 1)
        have hi_len : i < ((F_list.drop (c.Dlim + 1)).take (c.TA - (c.Dlim + 1))).length := by
          rw [List.length_take, List.length_drop, hF_len]; omega
        have hmem := List.getElem_mem hi_len
        have hge : 0 ≤ ((F_list.drop (c.Dlim + 1)).take (c.TA - (c.Dlim + 1)))[i] := by
          simpa using List.all_eq_true.mp hwinDlim_t _ hmem
        rw [List.getElem_take, List.getElem_drop,
          ← getD_eq_getElem_int (by rw [hF_len]; omega),
          show c.Dlim + 1 + i = n by omega,
          hF_pref.2 n (by omega)] at hge
        exact hge
      · exact le_trans hAnn (hF_ge_TA n (by omega))
    have hmargin_eq : ∀ n : Nat,
        (b c.k n : Int) - (b (c.k + 1) n : Int) =
        mulFPS (partFPS (oddGeB c.u)) F n := by
      intro n
      rw [bFPS_eq (by omega), bFPS_eq (by omega)]
      have hsub : mulFPS oddPartsFPS (bRatioFPS c.k) n -
          mulFPS oddPartsFPS (bRatioFPS (c.k + 1)) n =
          mulFPS oddPartsFPS R n := by
        unfold R marginRatio
        rw [mulFPS_sub_right]; rfl
      rw [hsub]
      have hS_nd : (c.base ++ parts).Nodup := by
        refine List.nodup_append.mpr ⟨hbase_nd, (nodup_oddLtList c.u).filter _, ?_⟩
        intro a ha1 b hb2 hab
        subst hab
        exact (hparts_odd a hb2).2.2.2 ha1
      have hS_odd : ∀ a ∈ c.base ++ parts, 1 ≤ a ∧ isOddB a = true := by
        intro a ha
        rcases List.mem_append.mp ha with h1 | h2
        · have := (hbase_props a h1).1
          exact ⟨by omega, by simp [isOddB, this]⟩
        · have := hparts_odd a h2
          exact ⟨this.1, by simp [isOddB, this.2.1]⟩
      have hfac := partFPS_remove_list (P := isOddB) (c.base ++ parts) hS_nd hS_odd
      have hpred : (fun x => isOddB x && !(x ∈ c.base ++ parts)) = oddGeB c.u := by
        funext x
        unfold isOddB oddGeB
        by_cases hx : x % 2 = 1
        · by_cases hlt : x < c.u
          · have hmem : x ∈ c.base ++ parts := by
              by_cases hb : x ∈ c.base
              · exact List.mem_append_left _ hb
              · refine List.mem_append_right _ ?_
                simp only [parts, List.mem_filter, Bool.not_eq_true',
                  decide_eq_false_iff_not, mem_oddLtList huodd]
                exact ⟨⟨hx, hlt⟩, hb⟩
            have hnotge : ¬ c.u ≤ x := by omega
            simp [hx, hmem, hnotge]
          · have hnotmem : x ∉ c.base ++ parts := by
              intro hm
              rcases List.mem_append.mp hm with h1 | h2
              · have := (hbase_props x h1).2; omega
              · have := (hparts_odd x h2).2.2.1; omega
            have hge : c.u ≤ x := by omega
            simp [hx, hnotmem, hge]
        · have hx_b : (x % 2 == 1) = false := beq_false_of_ne hx
          simp [hx_b]
      rw [hpred] at hfac
      have hF_eq : F = (c.base ++ parts).foldr div1Minus R := by
        unfold F Fprev G
        rw [hparts_eq, List.foldr_append, List.foldr_append, List.foldr_cons,
          List.foldr_nil, foldl_div1Minus_eq_foldr]
        have hcomm : ∀ (S : List Nat) (a : Nat) (f : FPS),
            div1Minus a (S.foldr div1Minus f) = S.foldr div1Minus (div1Minus a f) := by
          intro S a f; induction S with
          | nil => rfl
          | cons b T ih => simp only [List.foldr_cons, ← ih, div1Minus_comm]
        have hcomm_lists : ∀ (S T : List Nat) (f : FPS),
            S.foldr div1Minus (T.foldr div1Minus f) =
            T.foldr div1Minus (S.foldr div1Minus f) := by
          intro S T f; induction S with
          | nil => rfl
          | cons a S' ih => simp only [List.foldr_cons, ih, hcomm]
        rw [hcomm initParts lastA, hcomm c.base lastA, hcomm_lists initParts c.base]
      have hodd_mul : mulFPS oddPartsFPS R = mulFPS (partFPS (oddGeB c.u)) F := by
        unfold oddPartsFPS
        rw [hfac, hF_eq]
        have hmove : ∀ (S : List Nat) (g₁ g₂ : FPS),
            mulFPS (S.foldr div1Minus g₁) g₂ = mulFPS g₁ (S.foldr div1Minus g₂) := by
          intro S g₁ g₂; induction S with
          | nil => rfl
          | cons a T ih =>
            simp only [List.foldr_cons]
            rw [← div1Minus_mulFPS_left, ih, div1Minus_mulFPS_right]
        exact hmove (c.base ++ parts) (partFPS (oddGeB c.u)) R
      rw [hodd_mul]
    set fPref := F_list.take (c.Dlim + 1)
    have hfPref_pref : PrefixEq (c.Dlim + 1) fPref F :=
      prefixEq_take hF_pref (by omega)
    try dsimp only at hF
    rcases hscan : scanFPrefix 0 fPref with ⟨okOdd, minNeg, sumNeg⟩
    rw [hscan] at hF
    try dsimp only at hF
    rcases of_if_not_false hF with ⟨hsc_ok, hF⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsc_ok
    rcases hsc_ok with ⟨hokOdd, hsumNeg_le⟩
    have hsc_spec := scanFPrefix_spec fPref 0 fPref rfl (Nat.zero_le _)
    rw [hscan] at hsc_spec
    dsimp only at hsc_spec
    rcases hsc_spec with ⟨hneg_odd_raw, hsum_raw, hmin_raw⟩
    set okTrans : Bool :=
      if sumNeg == 0 then true
      else if minNeg + c.u < c.TA then
        checkEvenOffsetsGe c.A ((F_list.drop (minNeg + c.u)).take (c.TA - (minNeg + c.u)))
      else true
    try dsimp only at hF
    rcases of_if_not_false hF with ⟨htr_true, hF⟩
    have hmargin_hi : ∀ n, c.Dlim < n → 0 ≤ mulFPS (partFPS (oddGeB c.u)) F n := by
      by_cases hsn0 : sumNeg = 0
      · have hF_all_nn : ∀ m, 0 ≤ F m := by
          intro m
          by_cases hm : m ≤ c.Dlim
          · by_contra hlt
            have hlt' : fPref.getD m 0 < 0 := by
              rw [hfPref_pref.2 m (by omega)]; omega
            have hmem : m ∈ (Finset.range fPref.length).filter
                (fun r => 0 ≤ r ∧ fPref.getD r 0 < 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hfPref_pref.1]; omega),
                Nat.zero_le _, hlt'⟩
            have hle := Finset.single_le_sum (f := fun r => -fPref.getD r 0)
              (fun r hr => by simp only [Finset.mem_filter] at hr; linarith) hmem
            linarith
          · exact hF_hi m (by omega)
        intro n _
        unfold mulFPS
        refine Finset.sum_nonneg fun i _ =>
          mul_nonneg (by unfold partFPS; omega) (hF_all_nn (n - i))
      · have hsn_pos : 0 < sumNeg := by
          have hnn : 0 ≤ sumNeg := by
            rw [hsum_raw]
            refine Finset.sum_nonneg fun r hr => by
              simp only [Finset.mem_filter] at hr; linarith
          omega
        have hminNeg_odd : minNeg % 2 = 1 := by
          have hmin_mem : ∀ (idx : Nat) (xs : List Int),
              xs = fPref.drop idx → idx ≤ fPref.length →
              let (okO, mn, sn) := scanFPrefix idx xs
              okO = true → 0 < sn → mn % 2 = 1 := by
            intro idx xs
            induction xs generalizing idx with
            | nil => intro _ _ _ hsn; simp [scanFPrefix] at hsn
            | cons x tl ih =>
              intro hxs hidx
              have hidx_lt : idx < fPref.length := by
                by_contra hge
                have : fPref.drop idx = [] := List.drop_eq_nil_of_le (by omega)
                rw [this] at hxs; cases hxs
              have htl_eq : tl = fPref.drop (idx + 1) := by
                have hd := List.drop_eq_getElem_cons hidx_lt
                rw [hd] at hxs; exact (List.cons.inj hxs).2
              unfold scanFPrefix
              rcases hsc' : scanFPrefix (idx + 1) tl with ⟨oR, mR, sR⟩
              dsimp only
              by_cases hx : x < 0
              · simp only [hx, ↓reduceIte]
                by_cases hsr : (sR == 0) = true
                · simp only [hsr, ↓reduceIte]
                  intro hok _; simp only [Bool.and_eq_true, beq_iff_eq] at hok; exact hok.1
                · simp only [hsr, ↓reduceIte]
                  intro hok _
                  simp only [Bool.and_eq_true, beq_iff_eq] at hok
                  have hsR_pos : 0 < sR := by
                    have hspec' := scanFPrefix_spec fPref (idx + 1) tl htl_eq (by omega)
                    rw [hsc'] at hspec'; dsimp only at hspec'
                    have hnn : 0 ≤ sR := by
                      rw [hspec'.2.1]; refine Finset.sum_nonneg fun r hr => by
                        simp only [Finset.mem_filter] at hr; linarith
                    have hne0 : sR ≠ 0 := fun e => hsr (beq_iff_eq.mpr e)
                    omega
                  have hmR := ih (idx + 1) htl_eq (by omega)
                  rw [hsc'] at hmR; dsimp only at hmR
                  have hmR_odd := hmR hok.2 hsR_pos
                  by_cases hle : idx ≤ mR
                  · rw [min_eq_left hle]; exact hok.1
                  · rw [min_eq_right (by omega)]; exact hmR_odd
              · simp only [hx, ↓reduceIte]
                intro hok hpos
                have hmR := ih (idx + 1) htl_eq (by omega)
                rw [hsc'] at hmR; dsimp only at hmR
                exact hmR hok hpos
          have h := hmin_mem 0 fPref rfl (Nat.zero_le _)
          rw [hscan] at h; dsimp only at h
          exact h hokOdd hsn_pos
        refine transfer_nonneg (u := c.u) (Dlim := c.Dlim) (minNeg := minNeg)
          (A := c.A) (by omega) hAnn hF_hi ?_ ?_ ?_ ?_
        · intro r hr hFr
          exact hneg_odd_raw hokOdd r (Nat.zero_le _) (by rw [hfPref_pref.1]; omega)
            (by rw [hfPref_pref.2 r (by omega)]; exact hFr)
        · intro r hr hFr
          exact hmin_raw hsn_pos r (Nat.zero_le _) (by rw [hfPref_pref.1]; omega)
            (by rw [hfPref_pref.2 r (by omega)]; exact hFr)
        · have hsum_eq : ∑ r ∈ (Finset.range (c.Dlim + 1)).filter (fun r => F r < 0), -F r = sumNeg := by
            rw [hsum_raw, hfPref_pref.1]
            have hfi : (Finset.range (c.Dlim + 1)).filter (fun r => F r < 0) =
                (Finset.range (c.Dlim + 1)).filter (fun r => 0 ≤ r ∧ fPref.getD r 0 < 0) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_range, Nat.zero_le, true_and]
              constructor
              · rintro ⟨hr, h⟩; exact ⟨hr, by rw [hfPref_pref.2 r hr]; exact h⟩
              · rintro ⟨hr, h⟩; exact ⟨hr, by rw [← hfPref_pref.2 r hr]; exact h⟩
            rw [hfi]
            refine Finset.sum_congr rfl fun r hr => ?_
            simp only [Finset.mem_filter, Finset.mem_range] at hr
            rw [hfPref_pref.2 r hr.1]
          linarith
        · intro s hs hseven
          by_cases hlt : s < c.TA
          · have hlt_start : minNeg + c.u < c.TA := by omega
            have hsn0_b : (sumNeg == 0) = false := beq_false_of_ne hsn0
            unfold okTrans at htr_true
            simp only [hsn0_b, Bool.false_eq_true, ↓reduceIte, hlt_start] at htr_true
            set sl := (F_list.drop (minNeg + c.u)).take (c.TA - (minNeg + c.u))
            have hsl_len : sl.length = c.TA - (minNeg + c.u) := by
              rw [List.length_take, List.length_drop, hF_pref.1]
              have : c.TA ≤ Lparts := by rw [hF_pref.1] at hWA_len; omega
              omega
            have hi : s - (minNeg + c.u) < sl.length := by omega
            have hpar : (s - (minNeg + c.u)) % 2 = 0 := by omega
            have hge := checkEvenOffsetsGe_spec c.A sl htr_true (s - (minNeg + c.u)) hi hpar
            rw [getD_eq_getElem_int hi, List.getElem_take, List.getElem_drop,
              ← getD_eq_getElem_int (by rw [hF_pref.1]; omega),
              show minNeg + c.u + (s - (minNeg + c.u)) = s by omega,
              hF_pref.2 s (by rw [hF_pref.1] at hWA_len; omega)] at hge
            exact hge
          · exact hF_ge_TA s (by omega)
    set cm := cmax c.k
    try dsimp only at hF
    rcases of_if_not_false hF with ⟨hcm, hF⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hcm
    set tailOdds := oddRange c.u c.Dlim
    set D_list := tailOdds.foldr div1MinusList fPref
    have hD_pref : PrefixEq (c.Dlim + 1) D_list (tailOdds.foldr div1Minus F) :=
      prefixEq_foldr_div1MinusList tailOdds
        (fun a ha => by rcases (mem_oddRange huodd).mp ha with ⟨ha_odd, _, _⟩; omega)
        hfPref_pref
    have hD_check := checkDPrefix_spec c.k cm D_list 0 D_list rfl (Nat.zero_le _) hF
    intro n hne
    have hlt_iff : b c.k n < b (c.k + 1) n ↔
        (b c.k n : Int) - (b (c.k + 1) n : Int) < 0 := by omega
    rw [hlt_iff, hmargin_eq n]
    by_cases hnD : n ≤ c.Dlim
    · rw [mulFPS_oddGe_eq_prefix huodd F hnD,
        ← hD_pref.2 n (by omega)]
      exact hD_check n (Nat.zero_le _) (by rw [hD_pref.1]; omega) hne
    · have hnn := hmargin_hi n (by omega)
      constructor
      · intro hlt; omega
      · rintro ⟨h1, h2, _⟩
        rcases hcm with hlt3 | hleD
        · omega
        · omega

/-- **Sharded pure-kernel certificate soundness theorem**:
assembles separately kernel-verified `d`-chunks, merge check, Stage 1, `initParts` slices,
and Stage 2/3/4 final check into the exact unconditional failure-band theorem for `c.k`. -/
theorem bands_of_shardedCert (c : BandCert)
    (Lparts : Nat)
    (pi_chunks : List (List (Nat × List Int)))
    (R_chunks : List (List Int))
    (pi_tot : List (Nat × List Int))
    (R_tot : List Int)
    (G_out : List Int) (Z0_out : Nat)
    (initParts_exp : List Nat) (lastA : Nat)
    (prev_out : List Int) (Zprev_out : Nat)
    (hD : DChunkChain c.k c.J Lparts 0 (c.k / 2 + 1) [1] pi_chunks R_chunks)
    (hM : checkMergePiR c.k Lparts pi_chunks R_chunks pi_tot R_tot = true)
    (hS1 : checkStage1FromPiR c pi_tot R_tot G_out Z0_out = true)
    (hP : PartsChain initParts_exp G_out Z0_out prev_out Zprev_out)
    (hF : checkFinalFromPrev c initParts_exp lastA prev_out Zprev_out = true) :
    ∀ n : Nat, n ≠ c.k + 1 →
      (b c.k n < b (c.k + 1) n ↔ c.k + 3 ≤ n ∧ n ≤ c.k + cmax c.k ∧ (n - c.k) % 2 = 1) := by
  rcases checkMergePiR_spec hD hM with ⟨hpi_len, hpi_fst, hpi_per, hR_pref⟩
  rcases stage1_sound_from_piR hpi_len hpi_fst hpi_per hR_pref hS1 with
    ⟨hk2, _, hu3, huodd, hAnn, hbase_nd, hbase_props, hG_pref, hZ0_le, hG_ge⟩
  have hinit_pos : ∀ a ∈ initParts_exp, 1 ≤ a := by
    have hF' := hF
    unfold checkFinalFromPrev at hF'
    dsimp only at hF'
    cases hsl : splitLast ((oddLtList c.u).filter (fun a => !(a ∈ c.base))) with
    | none => rw [hsl] at hF'; cases hF'
    | some sp =>
      rcases sp with ⟨ip, la⟩
      rw [hsl] at hF'; dsimp only at hF'
      rcases of_if_not_false hF' with ⟨hmatch, _⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
      have hip : ip = initParts_exp := hmatch.1
      have hpeq := splitLast_spec hsl
      intro a ha
      have ha_mem : a ∈ (oddLtList c.u).filter (fun x => !(x ∈ c.base)) := by
        rw [hpeq, hip]; exact List.mem_append_left _ ha
      simp only [List.mem_filter, mem_oddLtList huodd] at ha_mem
      omega
  rcases PartsChain_spec Lparts hP (c.base.foldr div1Minus (marginRatio c.k))
      hinit_pos hG_pref hZ0_le hG_ge with ⟨hprev_pref, _, hprev_ge⟩
  exact final_sound_from_prev hk2 hu3 huodd hAnn hbase_nd hbase_props hprev_pref hprev_ge hF

end OddPartHooksQuZangConjectureFails.CertEngine
