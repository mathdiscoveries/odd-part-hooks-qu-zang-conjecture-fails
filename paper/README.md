# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Recompute the generated tables and values without manuscript data. | Sections 1, 3, 4, 7 | 3 s |
| `paper/figures/make_figures.py` | Generate the four 300-DPI figures of the paper on odd-part hook counts. | Section 7 | 5 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |
| `paper/replay/replay.sh` | Deterministic replay of the exact verifiers (Methods A, B and C). | Sections 4, 7 | not run for this page |
| `paper/replay/verify_diagrams.py` | Methods A1 & A2: - Method A1: Direct recursive enumeration of OddPart(n) with Young diagram conjugate hook lengths h(i,j) = lambda_i - j + lambda'_j - i + 1. | not named in the text | not run for this page |
| `paper/replay/verify_marked_positive.c` | Method B + IMG01 + TGC01 + OEIS A090868: - Method B: Strictly nonnegative, zero-cancellation marked-cell generating product for 1 <= k <= 181, 0 <= n <= 365 (exact 64-bit/128-bit integer arithmetic with explicit overflow assertions, NO Craig-Dawsey-Han / Theorem 3.1). | Sections 3, 4 | not run for this page |
| `paper/replay/verify_thm31_certs.c` | Method C (Qu-Zang Theorem 3.1 Eq. 3.1): Implements Craig-Dawsey-Han / Qu-Zang Theorem 3.1 verbatim in exact GMP integer/rational arithmetic. | Sections 3, 4 | not run for this page |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Complete odd-k negative sets for k in {3, 5, 7, 9, 11, 13}: finite near band plus every n >= N^\*(k) = 82, 587, 2202, 5908, 13009, 25122 | The full claim relies on a certificate. Partial Lean result: `OddPartHooksQuZangConjectureFails.Spec.compC_neg_set`. The complete classification for these six k is not proved in Lean and is not counted among the results that are. Two of its steps are, with their inputs as hypotheses, and both are among the compared theorems: Spec.compC_neg_set and Spec.compC_tail_neg. Their majorant hypothesis follows in the kernel from G = T V_k >= 0 (Spec.compC_maj_of_Gmaj through Spec.conv_qBig_Gmaj, Spec.qodd_eq_conv_qBig and Spec.b_eq_conv_ratio), G >= 0 follows by Spec.nonneg_of_bdiff_cert from the boundary and prefix checks and the universal fourth-difference inequality Delta_{315}^4 G(n) >= 0 for all n >= b (hypothesis htail), and htail follows in the kernel from the finite residue checks (Spec.htail_of_tail_checks through Spec.tail_residue and Spec.tail_decomp, stated for every u and every period h divisible by 1, 3, ..., 2u - 1 and applied at (u, h) = (5, 315), where Spec.Gser_five gives Gser 5 = Gmaj, and Spec.tail_decomp_Gmaj and Spec.tail_residue_Gmaj state the decomposition and the residue form for Gmaj itself); Spec.Gser_nonneg_of_tail_checks and Spec.compC_maj_of_tail_checks chain the residue, boundary and prefix checks to G >= 0 and to the majorant. Outside Lean: Dong-Ji log-concavity of q(n), n >= 33 (external_literature_not_in_mathlib); the evaluation of the finite residue checks (zero slopes and nonnegative minima at each of the 315 residues), the boundary and prefix checks on G, the ratio floor and the prefix n < 30000 (external_compute_scale). The C program paper/replay/verify_thm31_certs.c, with GMP, evaluates these finite checks: the residue checks are the hypotheses hslope and hmin of Spec.compC_maj_of_tail_checks, the boundary and prefix checks on G are its hypotheses hbdry and hpre, the scan of the signs is the hypothesis hprefix of Spec.compC_neg_set, and the ratio floor is the hypothesis hfloor of Spec.compC_tail_neg. The log-concavity of Dong and Ji is the hypothesis hLC. Lean does not evaluate them for these k. compute.py tests the majorant only for n up to 30000, which does not prove it for all n. The log of the run of December 30, 2026 is paper/replay/replay.log. | `paper/replay/replay.sh`, not run for this page; no record of its output lies beside it (Deterministic replay of the exact verifiers: Method A (verify_diagrams.py), Method B (verify_marked_positive.c, C+GMP) and Method C (verify_thm31_certs.c --side-15-17, C+GMP), compiled and run by `paper/replay/replay.sh`, not in this folder. The programs, the OEIS table b090868.txt they read and the run log replay.log are all in paper/replay of the public repository) |

The paper lists these external checks.

- `paper/replay/replay.sh`, not run for this page; no record of its output lies beside it checks the hypothesis Spec.CompDEndpointAt c for every 1 <= c <= 663 (the endpoint signs of Theorem 11: odd c at k = 20 for c <= 19 and at k = c + 1 for 21 <= c <= 663, even c at k = c), checked by verify_marked_positive.c (Method B) in exact integers through the coefficient recurrences that Spec.img01_eq proves correct (all of these signs are also proved in the kernel, by Spec.compD_endpoint); and, for Theorem 12, the exact prefix of D(k, n) for odd 3 <= k <= 13 through n = 30000, the ratio floor at M = 30000, J = 4000 and the six step-315 tail certificates with residual periods m/gcd(m, 315) and C = 190 (the data htail, hbdry, hpre of Spec.nonneg_of_bdiff_cert for a = Spec.Gmaj k C, from which Spec.compC_maj_of_Gmaj gives the majorant hypothesis hmaj of Spec.compC_tail_neg in the kernel), checked by verify_thm31_certs.c; under --side-15-17 also the k = 15 (M = 50000, C = 246) and k = 17 (M = 82000, C = 315) tail certificates.

## How to run

Start Python programs with `python3` from the directory containing the program.
From the repository root, run `bash paper/replay/replay.sh`.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. The `numbers.json` that they gave is the copy here, not the original that Checksums names beside it. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib, numpy.
The programs in C need a C compiler.

A folder that the paper names is here inside `paper/`: `replay/` is `paper/replay/`.

These files belong to the edition 2026-12-31-v9 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2026-12-31-v11 -->

## Checksums

`SHA256SUMS` covers the files that were laid into this folder and its subfolders for the paper, except this `README.md` and `SHA256SUMS` itself. A file here that it does not list comes with the Lean package. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `345f1fe051b6850ce36af269db2d3ef4dd26b4e352672dd8c72146e7f28ee5ff`; of this copy: `f061be18fed34c07f75e5aa3e87fdf6faf08524083c236f33b2114f645ac7d52`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and where no path is given the output goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
