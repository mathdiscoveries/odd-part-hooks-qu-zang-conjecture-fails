# Formalization Barriers (`odd-part-hooks-qu-zang-conjecture-fails`)

## Coverage Summary

- **Pure-kernel Lean 4 + Mathlib v4.35.0 coverage**: **12 / 13 main results**, **10 / 11 abstract claims**, and **83 / 84 claims** in the companion claim ledger (`https://mathdiscoveries.org/results/odd-part-hooks-qu-zang-conjecture-fails`; 15 / 16 manuscript trust-boundary claims) are proved unconditionally in the Lean 4 kernel with `0 sorry`, `0 native_decide`, and only the three standard axioms `[propext, Classical.choice, Quot.sound]`.
- **Palomar Comparator exposure**: **83 / 83** theorems in `Challenge.lean` / `Solution.lean` / `comparator.json`.
- **Unconditional kernel coverage closed beyond initial scope**:
  1. `thm_compD` (Near-Band Parity Law, Theorem `thm:compD`): previously conditional on 644 externally checked finite endpoint signs (`20 <= c <= 663`); now **100% unconditional in pure-kernel Lean 4** (`CompDEndpointsCore.lean` + `CompDEndpoints.lean` -> `Spec.compD_endpoint`, `Spec.compD`, `Spec.compD_even`, `Spec.compD_diag`).
  2. `thm_compC_b` (Uniform Odd-`k` Crossing Asymptotic, Theorem `thm:compC-asymp`): previously written-only beyond algebraic identities; now **100% unconditional in pure-kernel Lean 4** without relying on Dong–Ji Bessel asymptotics (`CompCAsympRoot.lean`, `CompCAsympGrid.lean`, `CompCAsympRatio.lean`, `CompCAsympGF.lean`, `CompCAsympSaddle.lean`, `CompCAsympMain.lean` -> `Spec.FkReal_unique_root`, `Spec.compC_asymp`).

---

## Remaining Irreducible Barrier: `thm_compC_a` (Theorem `thm:compC-finite`)

**Claim**: For each fixed odd `k in {3, 5, 7, 9, 11, 13}`, the negative set `Neg(k) = {n >= 0 : b(k, n) < b(k + 1, n)}` is exactly the union of the finite band `{k + c : c odd, 1 <= c <= c^0(k)}` and the infinite tail `{n >= N^*(k)}` where `(N^*(3), N^*(5), N^*(7), N^*(9), N^*(11), N^*(13)) = (82, 587, 2202, 5908, 13009, 25122)`.

### What IS Kernel-Proved in Lean 4

Every structural, combinatorial, generating-function, and periodic-residue deduction behind `thm:compC-finite` is proved unconditionally in pure-kernel Lean 4 (17 compared theorems):
- `Spec.qodd_pos`, `Spec.qodd_ratio_mono`, `Spec.compC_tail_neg`, `Spec.compC_neg_set`, `Spec.nonneg_of_bdiff_cert`
- `Spec.b_eq_conv_ratio`, `Spec.qodd_eq_conv_qBig`, `Spec.conv_qBig_Gmaj`, `Spec.compC_maj_of_Gmaj`
- `Spec.Gser_five`, `Spec.tail_decomp`, `Spec.tail_decomp_Gmaj`, `Spec.tail_residue`, `Spec.tail_residue_Gmaj`, `Spec.htail_of_tail_checks`, `Spec.Gser_nonneg_of_tail_checks`, `Spec.compC_maj_of_tail_checks`

### Two Irreducible External Barriers

1. **External published literature not in Mathlib (`external_literature_not_in_mathlib`)**:
   - The tail ratio monotonicity (`Spec.qodd_ratio_mono` / `Spec.compC_tail_neg`) takes as an explicit hypothesis the log-concavity inequality `q(r - 1) * q(r + 1) <= q(r)^2` for all `33 <= r < n` (`Sanity.dongJi_fails_32` verifies sharpness at `r = 32` in `Sanity.lean`).
   - This inequality is proved for all `r >= 33` by J. J. W. Dong and K. Q. Ji (*Higher order Turan inequalities for the distinct partition function*, J. Number Theory 260 (2024), Section 5, `doi:10.1016/j.jnt.2024.01.002`, `arXiv:2303.05243`) using Chern’s asymptotic formulas for eta quotients, bounds for the modified Bessel function I₁ and a finite check (see their pp. 3 and 25).

2. **Pure-kernel computation scale (`external_compute_scale`)**:
   - Discharging the finite hypotheses of `Spec.compC_neg_set` and `Spec.compC_maj_of_tail_checks` at `(u, h) = (5, 315)` for all six odd `k in {3, 5, 7, 9, 11, 13}` requires exact multi-precision integer evaluation of:
     - **Exact prefix `0 <= n < M = 30,000`**: classifying `b(k, n) < b(k + 1, n)` for every `n < 30,000` (the cutoff used by this certificate; the compared assembly theorem `Spec.compC_neg_set` requires `M >= N^*(13) = 25,122`). At `n = 30,000`, `q(30,000)` has 440 bits (133 decimal digits), and computing the exact hook tables via generating-function convolutions up to `n = 30,000` requires millions of multi-precision integer additions/subtractions (over `5.6 x 10^6` pentagonal-recurrence terms for `q(0..30,000)` alone, plus the marked-row convolutions).
     - **Exact ratio floor at `M = 30,000`**: verifying `C_k * q(30,000) < sum_{j=0}^{J_k} q(30,000 - j)` in exact multi-precision integer arithmetic (where `q(30,000)` has 440 bits / 133 decimal digits).
     - **Step-315 periodic-residue certificate checks**: evaluating `tailSlope 5 315 k B i = 0` and `0 <= tailMin 5 315 k C_k B i` for all `0 <= i < 315`, boundary blocks `B - 315 <= m < B` of orders `1 <= t <= 3`, and prefix `0 <= m < B` (`B = 1890` for `k <= 7`, `B = 2205` for `k >= 9`), with common residual-period scale `P_{315}(13) = 2288`.
   - Executing millions of exact multi-precision integer operations (on integers up to 440+ bits) inside the Lean 4 kernel reducer (without `native_decide`, which is forbidden) exceeds practical kernel reduction time and memory budgets by orders of magnitude.

### Programs and records for the finite checks

The program and data links point to the public `paper/` folder of this package, which holds the programs of the companion paper.

For each of the six odd `k` above, the [Python program `compute`](https://github.com/mathdiscoveries/odd-part-hooks-qu-zang-conjecture-fails/blob/main/paper/compute.py) checks the negative set by exact arithmetic through `n = 30,000`, including the prefix `0 <= n < 30,000` required by `Spec.compC_neg_set` at `M = 30,000`. It also computes the floor of `qWindow 30000 4000 / qodd 30000` as `191`, which exceeds `C = 190`. The public folder’s [`numbers.json`](https://github.com/mathdiscoveries/odd-part-hooks-qu-zang-conjecture-fails/blob/main/paper/numbers.json) records the six check results, the threshold pairs and the ratio floor.

[`paper/replay/verify_thm31_certs.c`](https://github.com/mathdiscoveries/odd-part-hooks-qu-zang-conjecture-fails/blob/main/paper/replay/verify_thm31_certs.c) checks the six step-315 tail certificates. A full replay needs Python 3, a C compiler and a separate installation of GMP. The [replay script](https://github.com/mathdiscoveries/odd-part-hooks-qu-zang-conjecture-fails/blob/main/paper/replay/replay.sh) also needs the Method A Python module [`verify_diagrams`](https://github.com/mathdiscoveries/odd-part-hooks-qu-zang-conjecture-fails/blob/main/paper/replay/verify_diagrams.py) and the OEIS file [`b090868.txt`](https://github.com/mathdiscoveries/odd-part-hooks-qu-zang-conjecture-fails/blob/main/paper/replay/b090868.txt). The Python module generates `diagrams_n35.json`. The program `paper/replay/verify_marked_positive.c` computes `method_b_table.bin` and writes it for the certificate checker; only then does it compare the entries with `1 <= k <= 35` and `0 <= n <= 35` with `diagrams_n35.json`, and the first-column counts `C(c)`, which it computes separately, with `b090868.txt`.

The [public folder’s README](https://github.com/mathdiscoveries/odd-part-hooks-qu-zang-conjecture-fails/blob/main/paper/README.md) records a rerun of the Python computation and states for each program whether it was run for that page. The [companion paper](https://mathdiscoveries.org/results/odd-part-hooks-qu-zang-conjecture-fails) reports that the authoring system reran Methods A, B and C. The paper draft’s `replay/replay.log` records exit status 0 for all three methods. The Lean receipt in `OddPartHooksQuZangConjectureFails/receipt.json` records the kernel checks. The public folder contains no record of an independent replay of the C certificates.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
