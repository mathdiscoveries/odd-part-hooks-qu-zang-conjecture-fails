# Three exact checks of the hook counts

**What the programs compute.** `verify_diagrams.py` counts hooks partition by
partition for n <= 35. `verify_marked_positive.c` computes the same table from a
generating product and extends it. `verify_thm31_certs.c` checks the
certificates for all large n in exact arithmetic.

**Which statement rests on them.** The theorem on the complete negative sets for
odd k in {3, 5, 7, 9, 11, 13} (`thm:compC-finite`): the finite scans to
n = 30,000 and the certificates for the rest.

**How to run them.** Python 3, a C compiler and GMP.

    bash replay.sh

**Expected output.** `replay.log`; the last line is
`REPLAY PASS: Methods A, B and C exited 0`. `b090868.txt` is the table of
sequence A090868 from the OEIS (https://oeis.org/A090868).

**What was rerun, on 25 December 2026.** `replay.sh` as a whole, in 118
seconds: exit status 0 and the same log, except for the folder name in one
line.
