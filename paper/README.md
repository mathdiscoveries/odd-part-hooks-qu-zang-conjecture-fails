# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Recompute the generated tables and values without manuscript data. | Sections 1, 3, 4, 7 | 3 s |
| `paper/figures/make_figures.py` | Generate the four 300-DPI figures of the paper on odd-part hook counts. | Section 7 | 4 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |
| `paper/replay/replay.sh` | Deterministic replay of the exact verifiers (Methods A, B and C). | Section 4 | not run for this page |
| `paper/replay/verify_diagrams.py` | Methods A1 & A2: - Method A1: Direct recursive enumeration of OddPart(n) with Young diagram conjugate hook lengths h(i,j) = lambda_i - j + lambda'_j - i + 1. | not named in the text | not run for this page |
| `paper/replay/verify_marked_positive.c` | Method B + IMG01 + TGC01 + OEIS A090868: - Method B: Strictly nonnegative, zero-cancellation marked-cell generating product for 1 <= k <= 181, 0 <= n <= 365 (exact 64-bit/128-bit integer arithmetic with explicit overflow assertions, NO Craig-Dawsey-Han / Theorem 3.1). | Sections 3, 4 | not run for this page |
| `paper/replay/verify_thm31_certs.c` | Method C (Qu-Zang Theorem 3.1 Eq. | Sections 3, 4 | not run for this page |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Complete odd-k negative sets for k in {3, 5, 7, 9, 11, 13}: finite near band plus every n >= N^\*(k) = 82, 587, 2202, 5908, 13009, 25122 | The full claim relies on a certificate. Partial Lean result: `OddPartHooksQuZangConjectureFails.Spec.compC_neg_set`. Partial Lean, not counted: Spec.compC_neg_set and Spec.compC_tail_neg; their majorant hypothesis follows in the kernel from G = T V_k >= 0 (Spec.compC_maj_of_Gmaj through Spec.conv_qBig_Gmaj, Spec.qodd_eq_conv_qBig and Spec.b_eq_conv_ratio), G >= 0 follows by Spec.nonneg_of_bdiff_cert from the boundary and prefix checks and the universal fourth-difference inequality Delta_{315}^4 G(n) >= 0 for all n >= b (hypothesis htail), and htail follows in the kernel from the finite residue checks (Spec.htail_of_tail_checks through Spec.tail_residue and Spec.tail_decomp, stated for every u and every period h divisible by 1, 3, ..., 2u - 1 and applied at (u, h) = (5, 315), where Spec.Gser_five gives Gser 5 = Gmaj, and Spec.tail_decomp_Gmaj and Spec.tail_residue_Gmaj state the decomposition and the residue form for Gmaj itself); Spec.Gser_nonneg_of_tail_checks and Spec.compC_maj_of_tail_checks chain the residue, boundary and prefix checks to G >= 0 and to the majorant. Outside Lean: Dong-Ji log-concavity of q(n), n >= 33 (external_literature_not_in_mathlib); the evaluation of the finite residue checks (zero slopes and nonnegative minima at each of the 315 residues), the boundary and prefix checks on G, the ratio floor and the prefix n < 30000 (external_compute_scale), replayed in C+GMP and by an evaluation of the Lean-defined checks. | `replay_falsifier_record.sh`, not in this folder (Deterministic replay of the falsifier-of-record exact verifiers: Method A (verify_diagrams.py), Method B (verify_marked_positive.c, C+GMP) and Method C (verify_thm31_certs.c --side-15-17, C+GMP), compiled and run from archived sources)<br>`verify_d1.py`, not in this folder (Builder independent exact-integer driver `verify_d1.py`, not in this folder (historical receipt: 5 of 5 legs and 27 of 27 even-k certificates PASS, 18 of 18 planted mutants rejected). Its binary hook-count tables (enum50.json, enum30.json, t51_50.bin, t41_120.bin, py41_120.json, t82_10000.bin, t82_1000.bin, py_k10_10000.json, py_k11_10000.json, t400_400.bin, t14_30000.bin, t18_82000.bin) and its transcriptions sb-table2.txt and b090868.txt live in the builder run root and are not archived; they are regenerated deterministically by the archived `hooktable.c`, not in this folder, `enum_diagrams.py`, not in this folder and `marked_row_series.py`, not in this folder) |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The Python import scan found matplotlib, numpy.
The programs in C need a C compiler.

These files belong to the edition 2026-12-28-v9 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `345f1fe051b6850ce36af269db2d3ef4dd26b4e352672dd8c72146e7f28ee5ff`; of this copy: `f061be18fed34c07f75e5aa3e87fdf6faf08524083c236f33b2114f645ac7d52`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
