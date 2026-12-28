/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.Defs
public import OddPartHooksQuZangConjectureFails.Core
public import OddPartHooksQuZangConjectureFails.Certs1
public import OddPartHooksQuZangConjectureFails.Certs2
public import OddPartHooksQuZangConjectureFails.Cert30
public import OddPartHooksQuZangConjectureFails.Cert32
public import OddPartHooksQuZangConjectureFails.Cert34
public import OddPartHooksQuZangConjectureFails.Cert36
public import OddPartHooksQuZangConjectureFails.Cert38
public import OddPartHooksQuZangConjectureFails.Cert40
public import OddPartHooksQuZangConjectureFails.Cert42
public import OddPartHooksQuZangConjectureFails.Cert44
public import OddPartHooksQuZangConjectureFails.Cert46
public import OddPartHooksQuZangConjectureFails.Cert48
public import OddPartHooksQuZangConjectureFails.Cert50
public import OddPartHooksQuZangConjectureFails.Cert52
public import OddPartHooksQuZangConjectureFails.Cert54
public import OddPartHooksQuZangConjectureFails.Cert56
public import OddPartHooksQuZangConjectureFails.Cert58
public import OddPartHooksQuZangConjectureFails.Cert60

/-!
# Qu–Zang Conjecture 1.7 fails (`OddPartHooksQuZangConjectureFails`)

Pure-kernel Lean 4 proofs of the first seven frozen statements in `Challenge.lean`
(parts (i)–(iv) of `theoretician/note-d1.md`), with zero `sorry`, zero
`native_decide`, zero external hypotheses, and standard axioms only.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails

open OddPartHooksQuZangConjectureFails.Core
open OddPartHooksQuZangConjectureFails.Certs1
open OddPartHooksQuZangConjectureFails.Certs2
open OddPartHooksQuZangConjectureFails.Cert30
open OddPartHooksQuZangConjectureFails.Cert32
open OddPartHooksQuZangConjectureFails.Cert34
open OddPartHooksQuZangConjectureFails.Cert36
open OddPartHooksQuZangConjectureFails.Cert38
open OddPartHooksQuZangConjectureFails.Cert40
open OddPartHooksQuZangConjectureFails.Cert42
open OddPartHooksQuZangConjectureFails.Cert44
open OddPartHooksQuZangConjectureFails.Cert46
open OddPartHooksQuZangConjectureFails.Cert48
open OddPartHooksQuZangConjectureFails.Cert50
open OddPartHooksQuZangConjectureFails.Cert52
open OddPartHooksQuZangConjectureFails.Cert54
open OddPartHooksQuZangConjectureFails.Cert56
open OddPartHooksQuZangConjectureFails.Cert58
open OddPartHooksQuZangConjectureFails.Cert60

/-- **(i)** The witness: `b(10, 13) = 5 < 6 = b(11, 13)`. -/
theorem witness : b 10 13 = 5 ∧ b 11 13 = 6 :=
  witness_proof

/-- **(ii)** The line `n = k + 3`: for every `k ≥ 3`, `b(k, k + 3) = 5` and
`b(k + 1, k + 3) = ⌊(k + 3)/2⌋`. -/
theorem line (k : Nat) (hk : 3 ≤ k) : b k (k + 3) = 5 ∧ b (k + 1) (k + 3) = (k + 3) / 2 :=
  line_proof k hk

/-- **(ii), consequence** The inequality fails at `n = k + 3` for every even `k ≥ 10`. -/
theorem fails_at_line (k : Nat) (he : k % 2 = 0) (hk : 10 ≤ k) :
    b k (k + 3) < b (k + 1) (k + 3) :=
  fails_at_line_proof k he hk

/-- Conjecture 1.7 is false. -/
theorem conjecture17_false : ¬ Conjecture17 :=
  conjecture17_false_proof

/-- **(iii)** `n = 13` is the least failure over all even `k ≥ 8` with `n ≠ k + 1`. -/
theorem least_failure (k n : Nat) (he : k % 2 = 0) (hk : 8 ≤ k) (hn : n ≠ k + 1)
    (hfail : b k n < b (k + 1) n) : 13 ≤ n :=
  least_failure_proof k n he hk hn hfail

/-- **(iv), k = 8** The conjecture holds at `k = 8` for every `n ≠ 9`. -/
theorem k_eight (n : Nat) (hn : n ≠ 9) : b 9 n ≤ b 8 n := by
  have h := band_8 n hn
  simp only [cmax] at h
  omega

private lemma band_iff_spec {k n : Nat}
    (h : b k n < b (k + 1) n ↔ k + 3 ≤ n ∧ n ≤ k + cmax k ∧ (n - k) % 2 = 1) :
    b k n < b (k + 1) n ↔ (k + 3 ≤ n ∧ (n - k) % 2 = 1 ∧ n - k ≤ cmax k) := by
  rw [h]; constructor <;> intro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by omega, by omega⟩

/-- **(iv), bands** For every even `8 ≤ k ≤ 60` and every `n ≠ k + 1`, the inequality fails
exactly at `n = k + c` with `c` odd and `3 ≤ c ≤ c_max(k)`. -/
theorem bands (k n : Nat) (he : k % 2 = 0) (hk₁ : 8 ≤ k) (hk₂ : k ≤ 60) (hn : n ≠ k + 1) :
    b k n < b (k + 1) n ↔ (k + 3 ≤ n ∧ (n - k) % 2 = 1 ∧ n - k ≤ cmax k) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14 ∨ k = 16 ∨ k = 18 ∨ k = 20 ∨
      k = 22 ∨ k = 24 ∨ k = 26 ∨ k = 28 ∨ k = 30 ∨ k = 32 ∨ k = 34 ∨
      k = 36 ∨ k = 38 ∨ k = 40 ∨ k = 42 ∨ k = 44 ∨ k = 46 ∨ k = 48 ∨
      k = 50 ∨ k = 52 ∨ k = 54 ∨ k = 56 ∨ k = 58 ∨ k = 60 := by omega
  · exact band_iff_spec (band_8 n hn)
  · exact band_iff_spec (band_10 n hn)
  · exact band_iff_spec (band_12 n hn)
  · exact band_iff_spec (band_14 n hn)
  · exact band_iff_spec (band_16 n hn)
  · exact band_iff_spec (band_18 n hn)
  · exact band_iff_spec (band_20 n hn)
  · exact band_iff_spec (band_22 n hn)
  · exact band_iff_spec (band_24 n hn)
  · exact band_iff_spec (band_26 n hn)
  · exact band_iff_spec (band_28 n hn)
  · exact band_iff_spec (band_30 n hn)
  · exact band_iff_spec (band_32 n hn)
  · exact band_iff_spec (band_34 n hn)
  · exact band_iff_spec (band_36 n hn)
  · exact band_iff_spec (band_38 n hn)
  · exact band_iff_spec (band_40 n hn)
  · exact band_iff_spec (band_42 n hn)
  · exact band_iff_spec (band_44 n hn)
  · exact band_iff_spec (band_46 n hn)
  · exact band_iff_spec (band_48 n hn)
  · exact band_iff_spec (band_50 n hn)
  · exact band_iff_spec (band_52 n hn)
  · exact band_iff_spec (band_54 n hn)
  · exact band_iff_spec (band_56 n hn)
  · exact band_iff_spec (band_58 n hn)
  · exact band_iff_spec (band_60 n hn)

end OddPartHooksQuZangConjectureFails
