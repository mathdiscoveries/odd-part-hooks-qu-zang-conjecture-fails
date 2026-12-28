/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.SpecDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd-`k` negative sets (Theorem `thm:compC-finite`): the exact implications

Pure-kernel glue from the atomic inputs of Theorem `thm:compC-finite` to its conclusion,
working directly over the frozen `Spec` definitions:

- `q(n) > 0`, since `(1, 1, …, 1)` is an odd-part partition of `n`;
- from log-concavity of `q` at every `33 ≤ r < n` (Dong and Ji prove it for every `r ≥ 33`),
  the ratio products satisfy `q(m − j) q(n) ≤ q(n − j) q(m)` for `j + 32 ≤ m ≤ n`;
- for `k ≥ 1`, `J + 32 ≤ M` and log-concavity of `q` at every `33 ≤ r < n`, the strict ratio
  floor `C q(M) < qWindow M J` and the majorant at `n ≥ M` give the strict tail sign
  `D(k, n) < 0`; with `Nstar ≤ M` and the exact prefix below `M` they give the classification of
  `n` in the negative set; the global forms over all `n`, from the full input `DongJiLogConcave`
  and the majorant at every `n ≥ M`, follow as corollaries;
- soundness of the step-`h` backward-difference certificate.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.CompC

open OddPartHooksQuZangConjectureFails.Spec

/-! ## Positivity of `q` -/

/-- With enough fuel and a largest-part bound `m ≥ 1`, the all-ones list is generated. -/
theorem replicate_mem_gen : ∀ f n m : Nat, n ≤ f → 1 ≤ m → List.replicate n 1 ∈ gen f n m
  | f, 0, _, _, _ => by cases f <;> simp [gen]
  | 0, _ + 1, _, hn, _ => by omega
  | f + 1, n + 1, m, hn, hm => by
    unfold gen
    simp only [List.mem_flatMap, List.mem_filter, List.mem_range', List.mem_map]
    refine ⟨1, ⟨⟨0, by omega, by simp⟩, rfl⟩, List.replicate n 1, ?_, rfl⟩
    simpa using replicate_mem_gen f n 1 (by omega) le_rfl

theorem qodd_pos (n : Nat) : 0 < qodd n := by
  cases n with
  | zero => decide
  | succ n => exact List.length_pos_of_mem (replicate_mem_gen (n + 1) (n + 1) (n + 1) le_rfl (by omega))

/-- Log-concavity of `q(n)` for every `n ≥ 33` (Dong and Ji, Section 5, p. 25), the atomic
external input of Theorem `thm:compC-finite`; it is never proved here. The compared statements
take only its instances below a given `n`. -/
def DongJiLogConcave : Prop :=
  ∀ n : Nat, 33 ≤ n → qodd (n - 1) * qodd (n + 1) ≤ qodd n * qodd n

/-! ## Ratio-product monotonicity -/

/-- One shift of the ratio product: `q(m − j)/q(m) ≤ q(m + 1 − j)/q(m + 1)` for
`j + 32 ≤ m < N`, from log-concavity at every `33 ≤ r < N`. -/
theorem shift_le (N : Nat) (hLC : ∀ r : Nat, 33 ≤ r → r < N → qodd (r - 1) * qodd (r + 1) ≤ qodd r * qodd r) :
    ∀ j m : Nat, j + 32 ≤ m → m < N → qodd (m - j) * qodd (m + 1) ≤ qodd (m + 1 - j) * qodd m
  | 0, m, _, _ => by simp [Nat.mul_comm]
  | j + 1, m, hjm, hmN => by
    have ih := shift_le N hLC j m (by omega) hmN
    -- `A = q(m − j − 1)`, `B = q(m − j)`, `E = q(m − j + 1)`, `X = q(m)`, `Y = q(m + 1)`.
    have hlc := hLC (m - j) (by omega) (by omega)
    have e1 : m - j - 1 = m - (j + 1) := by omega
    have e2 : m - j + 1 = m + 1 - j := by omega
    have e3 : m + 1 - (j + 1) = m - j := by omega
    rw [e1, e2] at hlc
    rw [e3]
    have hB := qodd_pos (m - j)
    have hE := qodd_pos (m + 1 - j)
    have key : (qodd (m - (j + 1)) * qodd (m + 1)) * (qodd (m - j) * qodd (m + 1 - j)) ≤
        (qodd (m - j) * qodd m) * (qodd (m - j) * qodd (m + 1 - j)) := by
      calc (qodd (m - (j + 1)) * qodd (m + 1)) * (qodd (m - j) * qodd (m + 1 - j))
          = (qodd (m - (j + 1)) * qodd (m + 1 - j)) * (qodd (m - j) * qodd (m + 1)) := by ring
        _ ≤ (qodd (m - j) * qodd (m - j)) * (qodd (m + 1 - j) * qodd m) :=
          Nat.mul_le_mul hlc ih
        _ = (qodd (m - j) * qodd m) * (qodd (m - j) * qodd (m + 1 - j)) := by ring
    exact Nat.le_of_mul_le_mul_right key (Nat.mul_pos hB hE)

/-- Ratio-product monotonicity up to `N`: `q(m − j) q(n) ≤ q(n − j) q(m)` for
`j + 32 ≤ m ≤ n ≤ N`, from log-concavity at every `33 ≤ r < N`. -/
theorem ratio_mono_le (N : Nat) (hLC : ∀ r : Nat, 33 ≤ r → r < N → qodd (r - 1) * qodd (r + 1) ≤ qodd r * qodd r)
    (j m n : Nat) (hjm : j + 32 ≤ m) (hmn : m ≤ n) (hnN : n ≤ N) :
    qodd (m - j) * qodd n ≤ qodd (n - j) * qodd m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    have hs := shift_le N hLC j n (by omega) (by omega)
    have hD := qodd_pos (n - j)
    have hN := qodd_pos n
    have key : (qodd (m - j) * qodd (n + 1)) * (qodd (n - j) * qodd n) ≤
        (qodd (n + 1 - j) * qodd m) * (qodd (n - j) * qodd n) := by
      calc (qodd (m - j) * qodd (n + 1)) * (qodd (n - j) * qodd n)
          = (qodd (m - j) * qodd n) * (qodd (n - j) * qodd (n + 1)) := by ring
        _ ≤ (qodd (n - j) * qodd m) * (qodd (n + 1 - j) * qodd n) :=
          Nat.mul_le_mul (ih (by omega)) hs
        _ = (qodd (n + 1 - j) * qodd m) * (qodd (n - j) * qodd n) := by ring
    exact Nat.le_of_mul_le_mul_right key (Nat.mul_pos hD hN)

theorem qodd_ratio_mono (j m n : Nat) (hjm : j + 32 ≤ m) (hmn : m ≤ n)
    (hLC : ∀ r : Nat, 33 ≤ r → r < n → qodd (r - 1) * qodd (r + 1) ≤ qodd r * qodd r) :
    qodd (m - j) * qodd n ≤ qodd (n - j) * qodd m :=
  ratio_mono_le n hLC j m n hjm hmn le_rfl

/-- The global form from the full Dong–Ji input. -/
theorem qodd_ratio_mono_of_dongJi (hLC : DongJiLogConcave) (j m n : Nat) (hjm : j + 32 ≤ m)
    (hmn : m ≤ n) : qodd (m - j) * qodd n ≤ qodd (n - j) * qodd m :=
  qodd_ratio_mono j m n hjm hmn (fun r hr _ => hLC r hr)

/-! ## Windows and prefix sums -/

/-- `S(k) = Σ_{i < k} q(i)`, so that `Q_1(n) = S(n + 1)`. -/
def Spre (k : Nat) : Nat := ((List.range k).map qodd).sum

theorem Spre_succ (k : Nat) : Spre (k + 1) = Spre k + qodd k := by
  simp [Spre, List.range_succ]

theorem qWindow_zero (n : Nat) : qWindow n 0 = qodd n := by
  simp [qWindow]

theorem qWindow_succ (n J : Nat) : qWindow n (J + 1) = qWindow n J + qodd (n - (J + 1)) := by
  simp [qWindow, List.range_succ (n := J + 1)]

theorem qWindow_add_Spre (n : Nat) :
    ∀ J : Nat, J ≤ n → qWindow n J + Spre (n - J) = Spre (n + 1)
  | 0, _ => by rw [qWindow_zero, Spre_succ, Nat.sub_zero, Nat.add_comm]
  | J + 1, hJ => by
    have ih := qWindow_add_Spre n J (by omega)
    have e : n - J = (n - (J + 1)) + 1 := by omega
    rw [e, Spre_succ] at ih
    rw [qWindow_succ]
    omega

theorem qWindow_le_Qsum (n J : Nat) (hJ : J ≤ n) : qWindow n J ≤ Qsum n := by
  have h := qWindow_add_Spre n J hJ
  have : Qsum n = Spre (n + 1) := rfl
  omega

/-- Termwise ratio comparison of the windows: `W(M, J) q(n) ≤ W(n, J) q(M)`. -/
theorem qWindow_mul_le (M n : Nat) (hMn : M ≤ n)
    (hLC : ∀ r : Nat, 33 ≤ r → r < n → qodd (r - 1) * qodd (r + 1) ≤ qodd r * qodd r) :
    ∀ J : Nat, J + 32 ≤ M → qWindow M J * qodd n ≤ qWindow n J * qodd M
  | 0, hJ => by
    rw [qWindow_zero, qWindow_zero]
    simpa using qodd_ratio_mono 0 M n (by omega) hMn hLC
  | J + 1, hJ => by
    rw [qWindow_succ, qWindow_succ, Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add (qWindow_mul_le M n hMn hLC J (by omega))
      (qodd_ratio_mono (J + 1) M n hJ hMn hLC)

/-! ## Tail sign and negative set -/

theorem compC_tail_neg (k C M J n : Nat) (hk : 1 ≤ k) (hJM : J + 32 ≤ M) (hMn : M ≤ n)
    (hfloor : C * qodd M < qWindow M J)
    (hLC : ∀ r : Nat, 33 ≤ r → r < n → qodd (r - 1) * qodd (r + 1) ≤ qodd r * qodd r)
    (hmaj : 2 * (k : Int) * ((k : Int) + 1) * ((b k n : Int) - (b (k + 1) n : Int)) ≤
      (C : Int) * (qodd n : Int) - (Qsum n : Int)) :
    b k n < b (k + 1) n := by
  have hqM := qodd_pos M
  have hqn := qodd_pos n
  have hlt : C * qodd n * qodd M < Qsum n * qodd M := by
    calc C * qodd n * qodd M = (C * qodd M) * qodd n := by ring
      _ < qWindow M J * qodd n := Nat.mul_lt_mul_of_pos_right hfloor hqn
      _ ≤ qWindow n J * qodd M := qWindow_mul_le M n hMn hLC J hJM
      _ ≤ Qsum n * qodd M := Nat.mul_le_mul_right _ (qWindow_le_Qsum n J (by omega))
  have hCQ : C * qodd n < Qsum n := Nat.lt_of_mul_lt_mul_right hlt
  have hCQ' : (C : Int) * (qodd n : Int) < (Qsum n : Int) := by exact_mod_cast hCQ
  by_contra hcon
  have hD : (0 : Int) ≤ (b k n : Int) - (b (k + 1) n : Int) := by omega
  have hk' : (0 : Int) ≤ 2 * (k : Int) * ((k : Int) + 1) := by positivity
  have := mul_nonneg hk' hD
  linarith [hmaj]

theorem compC_neg_set (k C M J c0 Nstar n : Nat) (hk : 1 ≤ k) (hJM : J + 32 ≤ M)
    (hNM : Nstar ≤ M) (hfloor : C * qodd M < qWindow M J)
    (hLC : ∀ r : Nat, 33 ≤ r → r < n → qodd (r - 1) * qodd (r + 1) ≤ qodd r * qodd r)
    (hmaj : M ≤ n →
      2 * (k : Int) * ((k : Int) + 1) * ((b k n : Int) - (b (k + 1) n : Int)) ≤
        (C : Int) * (qodd n : Int) - (Qsum n : Int))
    (hprefix : ∀ m : Nat, m < M →
      (b k m < b (k + 1) m ↔ ((k + 1 ≤ m ∧ m ≤ k + c0 ∧ (m - k) % 2 = 1) ∨ Nstar ≤ m))) :
    b k n < b (k + 1) n ↔ ((k + 1 ≤ n ∧ n ≤ k + c0 ∧ (n - k) % 2 = 1) ∨ Nstar ≤ n) := by
  by_cases hn : n < M
  · exact hprefix n hn
  · have hMn : M ≤ n := by omega
    exact ⟨fun _ => Or.inr (by omega),
      fun _ => compC_tail_neg k C M J n hk hJM hMn hfloor hLC (hmaj hMn)⟩

/-! ## The global forms from the full Dong–Ji input -/

theorem compC_tail_neg_of_dongJi (hLC : DongJiLogConcave) (k C M J : Nat) (hk : 1 ≤ k)
    (hJM : J + 32 ≤ M) (hfloor : C * qodd M < qWindow M J)
    (hmaj : ∀ n : Nat, M ≤ n →
      2 * (k : Int) * ((k : Int) + 1) * ((b k n : Int) - (b (k + 1) n : Int)) ≤
        (C : Int) * (qodd n : Int) - (Qsum n : Int)) :
    ∀ n : Nat, M ≤ n → b k n < b (k + 1) n := fun n hMn =>
  compC_tail_neg k C M J n hk hJM hMn hfloor (fun r hr _ => hLC r hr) (hmaj n hMn)

theorem compC_neg_set_of_dongJi (hLC : DongJiLogConcave) (k C M J c0 Nstar : Nat) (hk : 1 ≤ k)
    (hJM : J + 32 ≤ M) (hNM : Nstar ≤ M) (hfloor : C * qodd M < qWindow M J)
    (hmaj : ∀ n : Nat, M ≤ n →
      2 * (k : Int) * ((k : Int) + 1) * ((b k n : Int) - (b (k + 1) n : Int)) ≤
        (C : Int) * (qodd n : Int) - (Qsum n : Int))
    (hprefix : ∀ n : Nat, n < M →
      (b k n < b (k + 1) n ↔ ((k + 1 ≤ n ∧ n ≤ k + c0 ∧ (n - k) % 2 = 1) ∨ Nstar ≤ n))) :
    ∀ n : Nat, b k n < b (k + 1) n ↔
      ((k + 1 ≤ n ∧ n ≤ k + c0 ∧ (n - k) % 2 = 1) ∨ Nstar ≤ n) := fun n =>
  compC_neg_set k C M J c0 Nstar n hk hJM hNM hfloor (fun r hr _ => hLC r hr) (hmaj n) hprefix

/-! ## Soundness of the step-`h` backward-difference certificate -/

/-- One backward step, for `1 ≤ h ≤ B`: if `Δ_h f ≥ 0` on `n ≥ B` and `f ≥ 0` on the block
`B − h ≤ n < B`, then `f ≥ 0` on `n ≥ B`. -/
theorem nonneg_of_bdiff_step (f : Nat → Int) (h B : Nat) (hh : 1 ≤ h) (hB : h ≤ B)
    (hd : ∀ n : Nat, B ≤ n → 0 ≤ bdiff h f n)
    (hblk : ∀ n : Nat, B - h ≤ n → n < B → 0 ≤ f n) :
    ∀ n : Nat, B ≤ n → 0 ≤ f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have h1 := hd n hn
    unfold bdiff at h1
    simp only [show h ≤ n by omega, ↓reduceIte] at h1
    have h2 : 0 ≤ f (n - h) := by
      by_cases hc : n - h < B
      · exact hblk (n - h) (by omega) hc
      · exact ih (n - h) (by omega) (by omega)
    linarith

theorem bdiffIter_succ (h t : Nat) (a : Nat → Int) :
    bdiffIter h (t + 1) a = bdiff h (bdiffIter h t a) := rfl

theorem nonneg_of_bdiff_cert (a : Nat → Int) (h r B : Nat) (hh : 1 ≤ h) (hB : h ≤ B)
    (htail : ∀ n : Nat, B ≤ n → 0 ≤ bdiffIter h r a n)
    (hbdry : ∀ t : Nat, 1 ≤ t → t < r → ∀ n : Nat, B - h ≤ n → n < B → 0 ≤ bdiffIter h t a n)
    (hpre : ∀ n : Nat, n < B → 0 ≤ a n) :
    ∀ n : Nat, 0 ≤ a n := by
  -- Downward induction: `Δ_h^{r − s} a ≥ 0` on `n ≥ B` for every `s ≤ r`.
  have hall : ∀ s : Nat, s ≤ r → ∀ n : Nat, B ≤ n → 0 ≤ bdiffIter h (r - s) a n := by
    intro s
    induction s with
    | zero => intro _; simpa using htail
    | succ s ih =>
      intro hs
      have ih' := ih (by omega)
      have e : r - s = (r - (s + 1)) + 1 := by omega
      rw [e, bdiffIter_succ] at ih'
      refine nonneg_of_bdiff_step _ h B hh hB ih' ?_
      intro n hn1 hn2
      by_cases ht : r - (s + 1) = 0
      · rw [ht]; exact hpre n hn2
      · exact hbdry _ (by omega) (by omega) n hn1 hn2
  intro n
  by_cases hn : n < B
  · exact hpre n hn
  · have := hall r le_rfl n (by omega)
    rwa [Nat.sub_self] at this

end OddPartHooksQuZangConjectureFails.CompC
