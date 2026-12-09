# Refuting Qu-Zang Conjecture 1.7 on Odd-Part Partition Hooks: Exact Failure Bands, Complement Laws, and Crossings

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

Palomar’s comparison selects 83 theorems. These cover 12 of the companion paper’s 13 main results and 10 of its 11 abstract claims unconditionally in pure-kernel Lean 4 — including the full near-band parity law (`Spec.compD`, discharging all 644 finite endpoint signs `20 <= c <= 663` in the kernel) and the full uniform odd-`k` crossing asymptotic (`Spec.compC_asymp`, proved unconditionally via Cauchy saddle-point analysis without external Dong–Ji asymptotics). Only the six finite odd-hook classifications (`thm:compC-finite`, odd `3 <= k <= 13`) remain conditional on external C+GMP/Python certificates and Dong–Ji log-concavity; see `BARRIERS.md`.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/odd-part-hooks-qu-zang-conjecture-fails
- **Repository:** https://github.com/mathdiscoveries/odd-part-hooks-qu-zang-conjecture-fails
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **W. Craig, M. L. Dawsey, G.-N. Han**, *"Inequalities and asymptotics for hook numbers in restricted partitions"* ([arXiv:2311.15013](https://arxiv.org/abs/2311.15013), [doi:10.1016/j.jcta.2026.106176](https://doi.org/10.1016/j.jcta.2026.106176)) — Original source of the restricted-partition hook generating function adapted in Series.lean and Spec.b_eq_conv_ratio and the leading residue connected to Spec.laurent_Da (Theorems 2.1, 2.2, 5.6).
- **W. Qu, W. J. T. Zang**, *"On the hook length biases of the 2- and 3-regular partitions"* ([arXiv:2501.13753](https://arxiv.org/abs/2501.13753), [doi:10.1016/j.jnt.2025.08.016](https://doi.org/10.1016/j.jnt.2025.08.016)) — Proposes Conjecture 1.7 (even k >= 8) refuted by this package, restates the Craig-Dawsey-Han generating function as Theorem 3.1, derives the odd-index residue difference in Eq. (3.8) matched by Spec.laurent_Da, and proves Theorem 1.4 (odd k >= 3).
- **G. Singh, R. Barman**, *"Hook length biases in ordinary and t-regular partitions"* ([arXiv:2404.07485](https://arxiv.org/abs/2404.07485), [doi:10.1016/j.jnt.2024.05.001](https://doi.org/10.1016/j.jnt.2024.05.001)) — Theorem 1.7 proves the diagonals b(H, H) = floor((H+1)/2) and b(H, H+1) in {1, 2}, which are the c = 0 and c = 1 specializations of Spec.compB; also poses Conjecture 1.6.
- **E. Kim**, *"Inequalities and asymptotics for hook lengths in l-regular partitions and l-distinct partitions"* ([arXiv:2501.10916](https://arxiv.org/abs/2501.10916), [doi:10.1016/j.jmaa.2025.129599](https://doi.org/10.1016/j.jmaa.2025.129599)) — Section 1 unnumbered remark notes eventual nonnegativity b(k, n) >= b(k+1, n) for each fixed even k; Spec.bands independently proves this eventual nonnegativity (with exact finite exception sets) strictly for the finite range even 8 <= k <= 60 (no proof is supplied here for arbitrary even k > 60).
- **J. J. W. Dong, K. Q. Ji**, *"Higher order Turan inequalities for the distinct partition function"* ([arXiv:2303.05243](https://arxiv.org/abs/2303.05243), [doi:10.1016/j.jnt.2024.01.002](https://doi.org/10.1016/j.jnt.2024.01.002)) — Proves log-concavity q(n)^2 >= q(n-1)q(n+1) for n >= 33 (Section 5, taken as an explicit hypothesis in Spec.compC_tail_neg and Spec.compC_neg_set) and quantitative Bessel asymptotics (Theorems 1.2-1.3).
- **C. Ballantine, H. Burson, W. Craig, A. Folsom, B. Wen**, *"Hook length biases and general linear partition inequalities"* ([arXiv:2303.16512](https://arxiv.org/abs/2303.16512), [doi:10.1007/s40687-023-00402-1](https://doi.org/10.1007/s40687-023-00402-1)) — Initiates hook-length bias comparisons between odd-part and distinct-part partitions and poses the Section 7.1 question on varying hook length with n.
- **A. Knopfmacher, N. Robbins**, *"Identities for the total number of parts in partitions of integers"* ([https://combinatorialpress.com/um/vol67/](https://combinatorialpress.com/um/vol67/)) — Utilitas Mathematica 67 (2005), 9-18 (Introduction, p. 1 of preprint): derives the divisor-count convolution s(n) = sum_{i=1}^{n} d(i) p(n - i) for total parts in unrestricted partitions, matched by Spec.Tcount_eq_sum_tau (used in the divisor-cutoff lemma; no claims are made regarding other results of the paper or priority).
- **P. Erdos**, *"On an elementary proof of some asymptotic formulas in the theory of partitions"* ([doi:10.2307/1968802](https://doi.org/10.2307/1968802)) — Annals of Mathematics 43 (1942), no. 3, 437-450 (p. 437, Eq. (2)): states and proves by multiplicity counting the divisor-sum convolution n p(n) = sum_{j=1}^{n} sigma(j) p(n - j), matched by Spec.mul_pcount_eq_sum_sigma (used in the divisor-cutoff lemma; no claims are made regarding other results of the paper or priority).
- **V. Jovovic**, *"OEIS A090868: Number of partitions of n such that the set of odd parts has only one element"* ([OEIS A090868](https://oeis.org/A090868)) — Sequence matching the first-column count C(c) (Spec.Ccount) for c >= 1.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.
