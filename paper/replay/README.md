# Three exact checks of the hook counts

**What the programs compute.** `verify_diagrams.py` counts hooks partition by
partition for n <= 35. `verify_marked_positive.c` computes the same table from a
generating product and extends it. `verify_thm31_certs.c` checks the
certificates for all large n in exact arithmetic. For the six odd k it also scans the
signs of D(k, n) for 0 <= n <= 30,000. The inequality 2K D(k, n) <= C q(n) - Q_1(n) is
evaluated at each of these n by `compute.py`, not by the C program.

**Which statement rests on them.** The theorem on the complete negative sets for
odd k in {3, 5, 7, 9, 11, 13} (`thm:compC-finite`): the finite scans to
n = 30,000 and the certificates for the rest.

**How to run them.** Python 3, a C compiler and GMP.

    bash replay.sh

**Expected output.** `replay.log`; the last line is
`REPLAY PASS: Methods A, B and C exited 0`. `b090868.txt` is the table of
sequence A090868 from the OEIS (https://oeis.org/A090868).

**Reading the wedge line.** The wedge loop checks 9,810 pairs for even
k from 20 through 198 and 1 <= c <= k. The separate small-row loop
checks 70 pairs for even k from 10 through 18.

**What was rerun, on 30 December 2026.** `replay.sh` as a whole, in 89
seconds: exit status 0. `replay.log` is what it printed, with the folder name
in the line on `diagrams_n35.json` shortened to `replay-out/`.
