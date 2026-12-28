# Refuting Qu-Zang Conjecture 1.7 on Odd-Part Partition Hooks: Exact Failure Bands, Complement Laws, and Crossings

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

Palomar’s comparison selects 83 theorems. These cover 12 of the companion paper’s 13 main results and 10 of its 11 abstract claims unconditionally in pure-kernel Lean 4 — including the full near-band parity law (`Spec.compD`, covering `1 <= c <= k` including `c = 1`, i.e., `n = k + 1`, and discharging all 644 finite endpoint signs `20 <= c <= 663` in the kernel) and the full uniform odd-`k` crossing asymptotic (`Spec.compC_asymp`, proved unconditionally via Cauchy saddle-point analysis without external Dong–Ji asymptotics). Only the six finite odd-hook classifications (`thm:compC-finite`, odd `3 <= k <= 13`) remain conditional on external C+GMP/Python certificates and Dong–Ji log-concavity; see `BARRIERS.md`.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/odd-part-hooks-qu-zang-conjecture-fails
- **Repository:** https://github.com/mathdiscoveries/odd-part-hooks-qu-zang-conjecture-fails
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

`Challenge.lean` holds the intentional Palomar Comparator `sorry` placeholders for the 83 compared theorem statements, while `Solution.lean` and the audited library (`OddPartHooksQuZangConjectureFails/`) contain zero `sorry`, zero `native_decide`, and standard axioms only (`propext`, `Quot.sound`, `Classical.choice`). Local axiom verification in `OddPartHooksQuZangConjectureFails/Verify.lean` runs `#print axioms` on 1,014 distinct declarations across the library (covering all 83 Palomar-compared theorems plus supporting lemmas). Palomar Comparator checks `Solution.lean` against `Challenge.lean` after submission.

## Prior Work and Antecedents

- **W. Craig, M. L. Dawsey, and G.-N. Han**, *"Inequalities and asymptotics for hook numbers in restricted partitions"* (`doi:10.1016/j.jcta.2026.106176`) — Original source of the restricted-partition hook generating function adapted in Series.lean and Spec.b_eq_conv_ratio and the leading residue connected to Spec.laurent_Da (Theorems 2.1, 2.2, 5.6).
- **W. Qu and W. J. T. Zang**, *"On the hook length biases of the 2- and 3-regular partitions"* (`doi:10.1016/j.jnt.2025.08.016`) — Proposes Conjecture 1.7 (even k >= 8) refuted by this package, restates the Craig-Dawsey-Han generating function as Theorem 3.1, derives the odd-index residue difference in Eq. (3.8) matched by Spec.laurent_Da, and proves Theorem 1.4 (odd k >= 3).
- **G. Singh and R. Barman**, *"Hook length biases in ordinary and t-regular partitions"* (`doi:10.1016/j.jnt.2024.05.001`) — Theorem 1.7 proves the diagonals b(H, H) = floor((H+1)/2) and b(H, H+1) in {1, 2}, which are the c = 0 and c = 1 specializations of Spec.compB; also poses Conjecture 1.6.
- **E. Kim**, *"Inequalities and asymptotics for hook lengths in l-regular partitions and l-distinct partitions"* (`doi:10.1016/j.jmaa.2025.129599`) — Section 1 unnumbered remark notes eventual nonnegativity b(k, n) >= b(k+1, n) for each fixed even k; Spec.bands independently proves this eventual nonnegativity for n != k+1 (with exact finite exception sets n = k+c, c odd, 3 <= c <= cmax(k), excluding the n = k+1 diagonal) strictly for the finite range even 8 <= k <= 60 (no proof is supplied here for arbitrary even k > 60).
- **J. J. W. Dong and K. Q. Ji**, *"Higher order Turan inequalities for the distinct partition function"* (`doi:10.1016/j.jnt.2024.01.002`) — Proves log-concavity q(n)^2 >= q(n-1)q(n+1) for n >= 33 (Section 5, taken as an explicit hypothesis in Spec.compC_tail_neg and Spec.compC_neg_set) and quantitative Bessel asymptotics (Theorems 1.2-1.3).
- **C. Ballantine, H. Burson, W. Craig, A. Folsom, and B. Wen**, *"Hook length biases and general linear partition inequalities"* (`doi:10.1007/s40687-023-00402-1`) — Initiates hook-length bias comparisons between odd-part and distinct-part partitions and poses the Section 7.1 question on varying hook length with n.
- **A. Knopfmacher and N. Robbins**, *"Identities for the total number of parts in partitions of integers"* (`https://combinatorialpress.com/um/vol67/`) — Utilitas Mathematica 67 (2005), 9-18 (Introduction, p. 1 of preprint): derives the divisor-count convolution s(n) = sum_{i=1}^{n} d(i) p(n - i) for total parts in unrestricted partitions, matched by Spec.Tcount_eq_sum_tau (used in the divisor-cutoff lemma; no claims are made regarding other results of the paper or priority).
- **P. Erdos**, *"On an elementary proof of some asymptotic formulas in the theory of partitions"* (`doi:10.2307/1968802`) — Annals of Mathematics 43 (1942), no. 3, 437-450 (p. 437, Eq. (2)): states and proves by multiplicity counting the divisor-sum convolution n p(n) = sum_{j=1}^{n} sigma(j) p(n - j), matched by Spec.mul_pcount_eq_sum_sigma (used in the divisor-cutoff lemma; no claims are made regarding other results of the paper or priority).
- **V. Jovovic**, *"OEIS A090868: Number of partitions of n such that the set of odd parts has only one element"* (`https://oeis.org/A090868`) — Sequence matching the first-column count C(c) (Spec.Ccount) for c >= 1.
- **William Craig and Anna Pun**, *"Distribution properties for t-hooks in partitions"* (`arXiv:2006.13446`) — Background prior-work reference surfaced in litsearch.
- **Michael Griffin, Ken Ono, and Wei-Lun Tsai**, *"Distributions of Hook lengths in integer partitions"* (`arXiv:2201.06630`) — Background prior-work reference surfaced in litsearch.
- **William Craig**, *"On the coefficients of $q$-series and modular forms"* (`arXiv:2211.05072`) — Background prior-work reference surfaced in litsearch.
- **Tewodros Amdeberhan, George E. Andrews, Ken Ono, and Ajit Singh**, *"Hook lengths in self-conjugate partitions"* (`arXiv:2312.02933`) — Background prior-work reference surfaced in litsearch.
- **William Craig, Ken Ono, and Ajit Singh**, *"Distribution of hooks in self-conjugate partitions"* (`arXiv:2406.09059`) — Background prior-work reference surfaced in litsearch.
- **Catherine Cossaboom**, *"Hook length biases for self-conjugate partitions and partitions with distinct odd parts"* (`arXiv:2406.18480`) — Background prior-work reference surfaced in litsearch.
- **Gurinder Singh and Rupam Barman**, *"Hook length inequalities for $t$-regular partitions in the $t$-aspect"* (`arXiv:2410.15088`) — Background prior-work reference surfaced in litsearch.
- **Rupam Barman, Pankaj Jyoti Mahanta, and Gurinder Singh**, *"On hook length biases in $t$-regular partitions"* (`arXiv:2412.00973`) — Background prior-work reference surfaced in litsearch.
- **Hongshu Lin and Wenston J. T. Zang**, *"The inequality on the number of $1$-hooks, $2$-hooks and $3$-hooks in $t$-regular partitions"* (`arXiv:2504.21655`) — Background prior-work reference surfaced in litsearch.
- **Hongshu Lin and Wenston J. T. Zang**, *"Proof of Singh and Barman's conjecture on hook length biases"* (`arXiv:2510.19185`) — Background prior-work reference surfaced in litsearch.
- **Manjil P. Saikia and Prabal Talukdar**, *"Hook-Length Biases in $t$-regular partitions"* (`arXiv:2601.05592`) — Background prior-work reference surfaced in litsearch.
- **Aritram Dhar, Byungchan Kim, Eunmi Kim, and Ae Ja Yee**, *"Inequalities for the number of $t$-hooks in two partition classes arising from sum-product identities"* (`arXiv:2603.01112`) — Background prior-work reference surfaced in litsearch.
- **Nayandeep Deka Baruah, Hirakjyoti Das, Pankaj Jyoti Mahanta, and Manjil P. Saikia** (2026), *"Hook Length Biases in $t$-Core Partitions"* (`arXiv:2603.10140`) — Background prior-work reference (2026) surfaced in bib, litsearch.
- **Rupam Barman, Archit Deb, and Sayantan Ghorai**, *"Inequalities and asymptotics for hook numbers in two partition functions of MacMahon and Andrews"* (`arXiv:2610.33791`) — Background prior-work reference surfaced in litsearch.
- **Tapas Bhowmik and Wei-Lun Tsai**, *"Local Limit Theorems for Hook Lengths in Partitions"* (`doi:10.1007/s00026-024-00737-8`) — Background prior-work reference surfaced in litsearch.
- **Rupam Barman, Pankaj Jyoti Mahanta, and Gurinder Singh**, *"Hook length inequalities for t-regular partitions in the t-aspects: Part II"* (`doi:10.1007/s40993-025-00669-z`) — Background prior-work reference surfaced in litsearch.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
