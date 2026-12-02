/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.CompDEndpointsCore
public import OddPartHooksQuZangConjectureFails.SpecExportRec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unconditional Near-Band Parity Law (Theorem `thm:compD`)

Closes all 644 remaining finite endpoints `20 ≤ c ≤ 663` of `Spec.CompDEndpointAt c`
in pure-kernel Lean 4 by combining `CompDEndpointsCore` with `SpecExport` and
`SpecExportRec`, yielding unconditional proofs of `Spec.compD_endpoint`, `Spec.compD`,
`Spec.compD_even`, and `Spec.compD_diag`.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace OddPartHooksQuZangConjectureFails.CompDEndpoints

open OddPartHooksQuZangConjectureFails
open OddPartHooksQuZangConjectureFails.CompDEndpointsCore

private lemma spec_Fcount_le_Tcount (s : Nat) : Spec.Fcount s ≤ Spec.Tcount s := by
  unfold Spec.Fcount Spec.Tcount
  have h : ∀ l : List (List Nat),
      (l.map (fun ν => ν.length / 2)).sum ≤ (l.map List.length).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons]; omega
  exact h _

private lemma spec_Tcount_mono {s t : Nat} (hst : s ≤ t) : Spec.Tcount s ≤ Spec.Tcount t := by
  rw [Spec.Tcount_eq_sum_tau, Spec.Tcount_eq_sum_tau]
  unfold Spec.tauConv
  have hsp : List.range' 1 t = List.range' 1 s ++ List.range' (s + 1) (t - s) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.length_range'] at hi1
      by_cases hi : i < s
      · rw [List.getElem_append_left (by simp; omega), List.getElem_range', List.getElem_range']
      · rw [List.getElem_append_right (by simp; omega), List.getElem_range', List.getElem_range']
        simp; omega
  rw [hsp, List.map_append, List.sum_append]
  have hle : ∀ l : List Nat, (∀ j ∈ l, Spec.tauL j * Spec.pcount (s - j) ≤ Spec.tauL j * Spec.pcount (t - j)) →
      (l.map (fun j => Spec.tauL j * Spec.pcount (s - j))).sum ≤
      (l.map (fun j => Spec.tauL j * Spec.pcount (t - j))).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hl x (by simp)
      have h2 := ih (fun y hy => hl y (by simp [hy]))
      omega
  have hmain := hle (List.range' 1 s) (fun j _ =>
    Nat.mul_le_mul_left _ (Spec.pcount_mono (by omega)))
  omega

/-- Odd endpoints `c = 2s + 1` with `128 ≤ s ≤ 331` (`257 ≤ c ≤ 663`), using `5 T(s) < s p(s)`. -/
private lemma odd_endpoint_128_331 (s : Nat) (h1 : 128 ≤ s) (h2 : s ≤ 331) :
    Spec.b (2 * s + 2) (4 * s + 3) < Spec.b (2 * s + 3) (4 * s + 3) := by
  have hb1 := Spec.compB (2 * s + 1) (2 * s + 2) (by omega) (by omega)
  have hb2 := Spec.compB (2 * s) (2 * s + 3) (by omega) (by omega)
  rw [show 2 * s + 2 + (2 * s + 1) = 4 * s + 3 by omega,
    show (2 * s + 2) % 2 = 0 by omega] at hb1
  simp only [show ¬ (2 * s + 1) % 2 = 0 by omega, ↓reduceIte, zero_add] at hb1
  rw [show 2 * s + 3 + 2 * s = 4 * s + 3 by omega,
    show (2 * s + 3) % 2 = 1 by omega,
    Spec.Plin_odd _ _ (by omega),
    show 2 * s / 2 = s by omega, show (2 * s + 3 + 1) / 2 = s + 2 by omega] at hb2
  simp only [show (2 * s) % 2 = 0 by omega, ↓reduceIte] at hb2
  have h5 := check_5T_128_331 s h1 h2
  rw [Spec.lArr_eq, Spec.pArr_eq s s le_rfl] at h5
  have hR : (Spec.Rrow 0 (2 * s + 1) : Int) ≤
      Spec.Rrow 1 (2 * s) + Spec.pcount s + Spec.Tcount s := by
    exact_mod_cast Spec.Rrow_odd_excess_le s
  have hC : (Spec.Ccount (2 * s + 1) : Int) ≤ Spec.pcount s + 2 * Spec.Tcount s := by
    exact_mod_cast Spec.Ccount_odd_le s
  have hF : (0 : Int) ≤ Spec.Fcount s := Int.natCast_nonneg _
  have hC0 : (0 : Int) ≤ Spec.Ccount (2 * s) := Int.natCast_nonneg _
  have hlt : (Spec.b (2 * s + 2) (4 * s + 3) : Int) < Spec.b (2 * s + 3) (4 * s + 3) := by
    rw [hb1, hb2]
    push_cast
    linarith
  exact_mod_cast hlt

/-- Even endpoints `c = 2s` with `70 ≤ s ≤ 331` (`140 ≤ c ≤ 662`), using `4 T(s) + p(s) ≤ s p(s)`. -/
private lemma even_endpoint_70_331 (s : Nat) (h1 : 70 ≤ s) (h2 : s ≤ 331) :
    Spec.b (2 * s + 1) (4 * s) ≤ Spec.b (2 * s) (4 * s) := by
  have hb1 := Spec.compB (2 * s) (2 * s) (by omega) (by omega)
  have hb2 := Spec.compB (2 * s - 1) (2 * s + 1) (by omega) (by omega)
  rw [show 2 * s + 2 * s = 4 * s by omega,
    show (2 * s) % 2 = 0 by omega,
    Spec.Plin_even _ _ (by omega),
    show 2 * s / 2 = s by omega] at hb1
  simp only [↓reduceIte] at hb1
  rw [show 2 * s + 1 + (2 * s - 1) = 4 * s by omega,
    show (2 * s + 1) % 2 = 1 by omega] at hb2
  simp only [show ¬ (2 * s - 1) % 2 = 0 by omega, ↓reduceIte, zero_add] at hb2
  have h4 := check_4T_70_331 s h1 h2
  rw [Spec.lArr_eq, Spec.pArr_eq s s le_rfl] at h4
  have hR0 := Spec.Rrow_one_le_zero (2 * s - 1)
  rw [show 2 * s - 1 + 1 = 2 * s by omega] at hR0
  have hR : (Spec.Rrow 1 (2 * s - 1) : Int) ≤ Spec.Rrow 0 (2 * s) := by exact_mod_cast hR0
  have hC0 := Spec.Ccount_odd_le (s - 1)
  rw [show 2 * (s - 1) + 1 = 2 * s - 1 by omega] at hC0
  have hC : (Spec.Ccount (2 * s - 1) : Int) ≤ Spec.pcount (s - 1) + 2 * Spec.Tcount (s - 1) := by
    exact_mod_cast hC0
  have hp : (Spec.pcount (s - 1) : Int) ≤ Spec.pcount s := by
    exact_mod_cast Spec.pcount_mono (show s - 1 ≤ s by omega)
  have hT : (Spec.Tcount (s - 1) : Int) ≤ Spec.Tcount s := by
    exact_mod_cast spec_Tcount_mono (show s - 1 ≤ s by omega)
  have hF : (Spec.Fcount s : Int) ≤ Spec.Tcount s := by exact_mod_cast spec_Fcount_le_Tcount s
  have hC2s : (0 : Int) ≤ Spec.Ccount (2 * s) := Int.natCast_nonneg _
  have hle : (Spec.b (2 * s + 1) (4 * s) : Int) ≤ Spec.b (2 * s) (4 * s) := by
    rw [hb1, hb2]
    linarith
  exact_mod_cast hle

/-- Odd endpoints `c = 2s + 1` with `25 ≤ s ≤ 127` (`51 ≤ c ≤ 255`), via the `R`-free inequality. -/
private lemma odd_endpoint_25_127 (s : Nat) (h1 : 25 ≤ s) (h2 : s ≤ 127) :
    Spec.b (2 * s + 2) (4 * s + 3) < Spec.b (2 * s + 3) (4 * s + 3) := by
  have hb1 := Spec.compB (2 * s + 1) (2 * s + 2) (by omega) (by omega)
  have hb2 := Spec.compB (2 * s) (2 * s + 3) (by omega) (by omega)
  rw [show 2 * s + 2 + (2 * s + 1) = 4 * s + 3 by omega,
    show (2 * s + 2) % 2 = 0 by omega] at hb1
  simp only [show ¬ (2 * s + 1) % 2 = 0 by omega, ↓reduceIte, zero_add] at hb1
  rw [show 2 * s + 3 + 2 * s = 4 * s + 3 by omega,
    show (2 * s + 3) % 2 = 1 by omega,
    Spec.Plin_odd _ _ (by omega),
    show 2 * s / 2 = s by omega, show (2 * s + 3 + 1) / 2 = s + 2 by omega] at hb2
  simp only [show (2 * s) % 2 = 0 by omega, ↓reduceIte] at hb2
  have hRF := check_odd_Rfree_25_127 s h1 h2
  rw [Spec.lArr_eq, Spec.pArr_eq s s le_rfl, Spec.altArr_eq, Spec.cArr_eq, Spec.cArr_eq] at hRF
  have hR : (Spec.Rrow 0 (2 * s + 1) : Int) ≤
      Spec.Rrow 1 (2 * s) + Spec.pcount s + Spec.Tcount s := by
    exact_mod_cast Spec.Rrow_odd_excess_le s
  have hlt : (Spec.b (2 * s + 2) (4 * s + 3) : Int) < Spec.b (2 * s + 3) (4 * s + 3) := by
    rw [hb1, hb2]
    push_cast
    linarith
  exact_mod_cast hlt

/-- Even endpoints `c = 2s` with `10 ≤ s ≤ 69` (`20 ≤ c ≤ 138`), via the `R`-free inequality. -/
private lemma even_endpoint_10_69 (s : Nat) (h1 : 10 ≤ s) (h2 : s ≤ 69) :
    Spec.b (2 * s + 1) (4 * s) ≤ Spec.b (2 * s) (4 * s) := by
  have hb1 := Spec.compB (2 * s) (2 * s) (by omega) (by omega)
  have hb2 := Spec.compB (2 * s - 1) (2 * s + 1) (by omega) (by omega)
  rw [show 2 * s + 2 * s = 4 * s by omega,
    show (2 * s) % 2 = 0 by omega,
    Spec.Plin_even _ _ (by omega),
    show 2 * s / 2 = s by omega] at hb1
  simp only [↓reduceIte] at hb1
  rw [show 2 * s + 1 + (2 * s - 1) = 4 * s by omega,
    show (2 * s + 1) % 2 = 1 by omega] at hb2
  simp only [show ¬ (2 * s - 1) % 2 = 0 by omega, ↓reduceIte, zero_add] at hb2
  have hRF := check_even_Rfree_10_69 s h1 h2
  rw [Spec.lArr_eq, Spec.pArr_eq s s le_rfl, Spec.altArr_eq, Spec.cArr_eq, Spec.cArr_eq] at hRF
  have hR0 := Spec.Rrow_one_le_zero (2 * s - 1)
  rw [show 2 * s - 1 + 1 = 2 * s by omega] at hR0
  have hR : (Spec.Rrow 1 (2 * s - 1) : Int) ≤ Spec.Rrow 0 (2 * s) := by exact_mod_cast hR0
  have hle : (Spec.b (2 * s + 1) (4 * s) : Int) ≤ Spec.b (2 * s) (4 * s) := by
    rw [hb1, hb2]
    linarith
  exact_mod_cast hle

/-- Odd endpoints `c ∈ {21, 23, ..., 49}`, via memoized `img01` kernel evaluation. -/
private lemma odd_endpoint_21_49 (c : Nat) (h1 : 21 ≤ c) (h2 : c ≤ 49) (ho : c % 2 = 1) :
    Spec.b (c + 1) (c + 1 + c) < Spec.b (c + 2) (c + 1 + c) := by
  have h := check_odd_img01_21_49 c h1 h2 ho
  rw [Spec.img01_eq (c + 1) c (Nat.max_le.mpr ⟨by omega, by omega⟩),
    Spec.img01_eq (c + 2) (c - 1) (Nat.max_le.mpr ⟨by omega, by omega⟩),
    show c + 2 + (c - 1) = c + 1 + c by omega] at h
  exact_mod_cast h

/-- **Every endpoint sign of Theorem `thm:compD` holds unconditionally.** -/
theorem compD_endpoint (c : Nat) : Spec.CompDEndpointAt c := by
  by_cases h19 : c ≤ 19
  · exact Spec.compD_endpoint_le19 c h19
  · unfold Spec.CompDEndpointAt
    simp only [h19, ↓reduceIte]
    by_cases h663 : c ≤ 663
    · simp only [h663, ↓reduceIte]
      by_cases ho : c % 2 = 1
      · simp only [ho, ↓reduceIte]
        by_cases h49 : c ≤ 49
        · exact odd_endpoint_21_49 c (by omega) h49 ho
        · obtain ⟨s, rfl⟩ : ∃ s, c = 2 * s + 1 := ⟨c / 2, by omega⟩
          rw [show 2 * s + 1 + 1 = 2 * s + 2 by omega,
            show 2 * s + 2 + (2 * s + 1) = 4 * s + 3 by omega,
            show 2 * s + 1 + 2 = 2 * s + 3 by omega]
          by_cases h127 : s ≤ 127
          · exact odd_endpoint_25_127 s (by omega) h127
          · exact odd_endpoint_128_331 s (by omega) (by omega)
      · simp only [ho, ↓reduceIte]
        obtain ⟨s, rfl⟩ : ∃ s, c = 2 * s := ⟨c / 2, by omega⟩
        rw [show 2 * s + 2 * s = 4 * s by omega]
        by_cases h69 : s ≤ 69
        · exact even_endpoint_10_69 s (by omega) h69
        · exact even_endpoint_70_331 s (by omega) (by omega)
    · simp only [h663, ↓reduceIte]

/-- **Unconditional Near-Band Parity Law (Theorem `thm:compD`).**
For every even `k ≥ 20` and `1 ≤ c ≤ k`, `b(k, k + c) < b(k + 1, k + c)` if and only if `c` is odd. -/
theorem compD (k c : Nat) (he : k % 2 = 0) (hk : 20 ≤ k) (hc : 1 ≤ c) (hck : c ≤ k) :
    Spec.b k (k + c) < Spec.b (k + 1) (k + c) ↔ c % 2 = 1 :=
  Spec.compD_of_endpoints k c he hk hc hck (compD_endpoint c)

/-- **Unconditional Even-Complement Dominance (Theorem `thm:compD`).**
For every even `k` and even `2 ≤ c ≤ k`, `b(k + 1, k + c) ≤ b(k, k + c)`. -/
theorem compD_even (k c : Nat) (he : k % 2 = 0) (hc : c % 2 = 0) (hc2 : 2 ≤ c) (hck : c ≤ k) :
    Spec.b (k + 1) (k + c) ≤ Spec.b k (k + c) :=
  Spec.compD_even_of_endpoints k c he hc hc2 hck (compD_endpoint c)

/-- **Unconditional Diagonal Failure (Theorem `thm:compD`).**
For every `m ≥ 9` (`k = 2m + 2 ≥ 20`), `b(2m + 2, 4m + 3) < b(2m + 3, 4m + 3)`. -/
theorem compD_diag (m : Nat) (hm : 9 ≤ m) :
    Spec.b (2 * m + 2) (4 * m + 3) < Spec.b (2 * m + 3) (4 * m + 3) :=
  Spec.compD_diag_of_endpoints m hm (compD_endpoint (2 * m + 1))

end OddPartHooksQuZangConjectureFails.CompDEndpoints
