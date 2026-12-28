/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OddPartHooksQuZangConjectureFails.SpecDefsTail
public import OddPartHooksQuZangConjectureFails.CompCTail

/-!
# Frozen `Spec` exports for the periodic-residue tail of Theorem `thm:compC-finite`
(`SpecExportTail`)

Exports under `OddPartHooksQuZangConjectureFails.Spec`, statement for statement, the theorems on
the step-`h` majorant certificate, delegating to the pure-kernel proofs in `CompCTail.lean`. Let
`u, h ≥ 1` with `h` divisible by `1, 3, …, 2u − 1`, and let `B ≥ u h + deg ρ`. The finite residue
checks give the tail hypothesis `htail` of `nonneg_of_bdiff_cert`. Together with nonnegativity of
the differences of orders `1 ≤ t < u − 1` on the boundary block `B − h ≤ m < B` and of `G_u` on the
prefix `m < B`, they give `[x^n] G_u ≥ 0` for every `n` and, for `k ≥ 1`, the majorant hypothesis
of `compC_tail_neg`. The certificate of the
paper is the case `u = 5`, `h = 315`, where `Gser 5 = Gmaj`.

Generated and checked by AI systems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace OddPartHooksQuZangConjectureFails.Spec

/-! ## Periodic-residue tail of the majorant certificate (`thm:compC-finite`) -/

/-- The certified series of the step-`315` certificate is the case `u = 5` of `G_u = T_u V_k`:
`Gser 5 = Gmaj`, so the theorems below at `(u, h) = (5, 315)` are about the series `G`. -/
theorem Gser_five : Gser 5 = Gmaj := by
  exact OddPartHooksQuZangConjectureFails.CompCTail.Gser_five

/-- The decomposition of the certified series: for `u ≥ 1` and `h ≥ 1` divisible by
`1, 3, …, 2u − 1`, `Δ_h^{u−1} G_u = C B_{u,h}/(1 − x^h) + Σ_s B_{u,h} ρ_s/((1 − x^s)(1 − x^h))`,
coefficient by coefficient, at every `n`. -/
theorem tail_decomp (u h k C n : Nat) (hu : 1 ≤ u) (hh : 1 ≤ h)
    (hdiv : ∀ t : Nat, t < u → h % (2 * t + 1) = 0) :
    bdiffIter h (u - 1) (Gser u k C) n =
      (C : Int) * divX h (tailPoly u h) n + tailCompSum u h k n := by
  exact OddPartHooksQuZangConjectureFails.CompCTail.tail_decomp u h k C n hu hh hdiv

/-- The residue form of the tail: for `u ≥ 1`, `h ≥ 1` divisible by `1, 3, …, 2u − 1`,
`B ≥ u h + deg ρ`, and all `i`, `j`,
`P_h Δ_h^{u−1} G_u(B + i + jh) = P_h C [x^{B+i}] B_{u,h}/(1 − x^h) + Σ_s φ_{s,i}(j mod p_s) + j σ_i`;
the first term does not depend on `j`, and each `φ_{s,i}` enters only through `j mod p_s`. -/
theorem tail_residue (u h k C B i j : Nat) (hu : 1 ≤ u) (hh : 1 ≤ h)
    (hdiv : ∀ t : Nat, t < u → h % (2 * t + 1) = 0) (hB : u * h + tailNumDeg k ≤ B) :
    (tailScale h k : Int) * bdiffIter h (u - 1) (Gser u k C) (B + i + h * j) =
      (tailScale h k : Int) * (C : Int) * divX h (tailPoly u h) (B + i) +
        tailPhiSum u h k B i j + (j : Int) * tailSlope u h k B i := by
  exact OddPartHooksQuZangConjectureFails.CompCTail.tail_residue u h k C B i j hu hh hdiv hB

/-- The decomposition for the certified series `G = T V_k` itself at `h = 315`:
`Δ_315^4 G = C B/(1 − x^315) + Σ_s B ρ_s/((1 − x^s)(1 − x^315))`, coefficient by coefficient. -/
theorem tail_decomp_Gmaj (k C n : Nat) :
    bdiffIter 315 4 (Gmaj k C) n =
      (C : Int) * divX 315 (tailPoly 5 315) n + tailCompSum 5 315 k n := by
  exact OddPartHooksQuZangConjectureFails.CompCTail.tail_decomp_Gmaj k C n

/-- The residue form for `G = T V_k` itself at `h = 315`, for `B ≥ 5 · 315 + deg ρ`:
`P Δ_315^4 G(B + i + 315 j) = P C [x^{B+i}] B/(1 − x^315) + Σ_s φ_{s,i}(j mod p_s) + j σ_i`. -/
theorem tail_residue_Gmaj (k C B i j : Nat) (hB : 5 * 315 + tailNumDeg k ≤ B) :
    (tailScale 315 k : Int) * bdiffIter 315 4 (Gmaj k C) (B + i + 315 * j) =
      (tailScale 315 k : Int) * (C : Int) * divX 315 (tailPoly 5 315) (B + i) +
        tailPhiSum 5 315 k B i j + (j : Int) * tailSlope 5 315 k B i := by
  exact OddPartHooksQuZangConjectureFails.CompCTail.tail_residue_Gmaj k C B i j hB

/-- **Periodic-residue tail (`htail`).** For `u ≥ 1`, `h ≥ 1` divisible by `1, 3, …, 2u − 1`, and
`B ≥ u h + deg ρ`, if every residue `0 ≤ i < h` has zero total slope and a nonnegative certified
lower bound, then `Δ_h^{u−1} G_u(n) ≥ 0` for every `n ≥ B`. -/
theorem htail_of_tail_checks (u h k C B : Nat) (hu : 1 ≤ u) (hh : 1 ≤ h)
    (hdiv : ∀ t : Nat, t < u → h % (2 * t + 1) = 0) (hB : u * h + tailNumDeg k ≤ B)
    (hslope : ∀ i : Nat, i < h → tailSlope u h k B i = 0)
    (hmin : ∀ i : Nat, i < h → 0 ≤ tailMin u h k C B i) :
    ∀ n : Nat, B ≤ n → 0 ≤ bdiffIter h (u - 1) (Gser u k C) n := by
  exact OddPartHooksQuZangConjectureFails.CompCTail.htail_of_tail_checks u h k C B hu hh hdiv hB hslope
    hmin

/-- For `u ≥ 1`, `h ≥ 1` divisible by `1, 3, …, 2u − 1`, and `B ≥ u h + deg ρ`, the finite
residue checks, the boundary block `B − h ≤ m < B` of the differences of orders `1 ≤ t < u − 1`,
and the prefix `m < B` give `[x^n] G_u ≥ 0` for every `n`. -/
theorem Gser_nonneg_of_tail_checks (u h k C B : Nat) (hu : 1 ≤ u) (hh : 1 ≤ h)
    (hdiv : ∀ t : Nat, t < u → h % (2 * t + 1) = 0) (hB : u * h + tailNumDeg k ≤ B)
    (hslope : ∀ i : Nat, i < h → tailSlope u h k B i = 0)
    (hmin : ∀ i : Nat, i < h → 0 ≤ tailMin u h k C B i)
    (hbdry : ∀ t : Nat, 1 ≤ t → t < u - 1 → ∀ m : Nat, B - h ≤ m → m < B →
      0 ≤ bdiffIter h t (Gser u k C) m)
    (hpre : ∀ m : Nat, m < B → 0 ≤ Gser u k C m) :
    ∀ n : Nat, 0 ≤ Gser u k C n := by
  exact OddPartHooksQuZangConjectureFails.CompCTail.Gser_nonneg_of_tail_checks u h k C B hu hh hdiv hB hslope hmin hbdry
    hpre

/-- **The majorant from the finite checks.** For `u ≥ 1`, `h ≥ 1` divisible by `1, 3, …, 2u − 1`,
`k ≥ 1`, and `B ≥ u h + deg ρ`, the finite residue checks, the boundary block, and the prefix of
`G_u` give `2k(k + 1) D(k, n) ≤ C q(n) − Q_1(n)` at every `n`. -/
theorem compC_maj_of_tail_checks (u h k C B n : Nat) (hu : 1 ≤ u) (hh : 1 ≤ h)
    (hdiv : ∀ t : Nat, t < u → h % (2 * t + 1) = 0) (hk : 1 ≤ k) (hB : u * h + tailNumDeg k ≤ B)
    (hslope : ∀ i : Nat, i < h → tailSlope u h k B i = 0)
    (hmin : ∀ i : Nat, i < h → 0 ≤ tailMin u h k C B i)
    (hbdry : ∀ t : Nat, 1 ≤ t → t < u - 1 → ∀ m : Nat, B - h ≤ m → m < B →
      0 ≤ bdiffIter h t (Gser u k C) m)
    (hpre : ∀ m : Nat, m < B → 0 ≤ Gser u k C m) :
    2 * (k : Int) * ((k : Int) + 1) * ((b k n : Int) - (b (k + 1) n : Int)) ≤
      (C : Int) * (qodd n : Int) - (Qsum n : Int) := by
  exact OddPartHooksQuZangConjectureFails.CompCTail.compC_maj_of_tail_checks u h k C B n hu hh hdiv hk hB hslope hmin
    hbdry hpre

end OddPartHooksQuZangConjectureFails.Spec
