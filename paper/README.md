# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation of every computed number in the Draft 4 manuscript. | Sections 1, 3, 4, 7 | 3 s |
| `paper/figures/make_figures.py` | Generate all four 300-DPI figures for odd-part-hooks-qu-zang-conjecture-fails Draft 4. | Section 7 | 5 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |
| `paper/replay/replay.sh` | Deterministic replay of the exact verifiers (Methods A, B and C). | Section 4 | not run for this page |
| `paper/replay/verify_marked_positive.c` | Method B + IMG01 + TGC01 + OEIS A090868: - Method B: Strictly nonnegative, zero-cancellation marked-cell generating product for 1 <= k <= 181, 0 <= n <= 365 (exact 64-bit/128-bit integer arithmetic with explicit overflow assertions, NO Craig-Dawsey-Han / Theorem 3.1). | Sections 3, 4 | not run for this page |
| `paper/replay/verify_thm31_certs.c` | Method C (Qu-Zang Theorem 3.1 Eq. | Sections 3, 4 | not run for this page |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Complete odd-k negative sets for k in {3, 5, 7, 9, 11, 13}: finite near band plus every n >= N^*(k) = 82, 587, 2202, 5908, 13009, 25122 | by the program, not in Lean | `replay_falsifier_record.sh`, not in this folder, `verify_d1.py`, not in this folder |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.
The programs in C need a C compiler.

These files belong to the edition 2026-12-27-v7 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `342ce56e6fc23f14df43a4a33aaa5439b0d21c6d5bdde599c29a379ec9dd2f8e`; of this copy: `f1f6b776197724b2c160bc8114ab7d9d7714b7fbe8e31aa61a9181ef72338677`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
