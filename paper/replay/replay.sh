#!/usr/bin/env bash
# Deterministic replay of the exact verifiers (Methods A, B and C).
#
# Run from any folder:
#   bash replay.sh
#
# Method A (verify_diagrams.py) writes the n <= 35 diagram table diagrams_n35.json; Method B
# (verify_marked_positive.c) reads it and the OEIS b-file b090868.txt, checks the finite join
# 1 <= c <= 663 of Theorem 11 at its required endpoints (odd c at k = max(20, c + 1), even c at
# k = max(20, c) and at k = c), and writes method_b_table.bin; Method C (verify_thm31_certs.c)
# reads method_b_table.bin and checks the 27 even-k certificates, the odd-k scans through
# n = 30000, the six step-315 tail certificates with C = 190, and, under --side-15-17, the
# k = 15 (n <= 50000, C = 246) and k = 17 (n <= 82000, C = 315) tail certificates.
# Intermediate files go to replay-out/ beside this script.
set -euo pipefail
FR=$(cd "$(dirname "$0")" && pwd)
OUT=$FR/replay-out
mkdir -p "$OUT"
GMP_PREFIX=$(brew --prefix gmp 2>/dev/null || echo /usr/local)
echo "== Method A: verify_diagrams.py =="
REPLAY_OUT_DIR="$OUT" python3 "$FR/verify_diagrams.py"
echo "== Method B: verify_marked_positive.c =="
cc -O2 -I"$GMP_PREFIX/include" -o "$OUT/verify_marked_positive" \
  "$FR/verify_marked_positive.c" -L"$GMP_PREFIX/lib" -lgmp 2>/dev/null
"$OUT/verify_marked_positive" "$OUT/diagrams_n35.json" \
  "$FR/b090868.txt" "$OUT/method_b_table.bin"
echo "== Method C: verify_thm31_certs.c --side-15-17 =="
cc -O2 -I"$GMP_PREFIX/include" -o "$OUT/verify_thm31_certs" \
  "$FR/verify_thm31_certs.c" -L"$GMP_PREFIX/lib" -lgmp 2>/dev/null
"$OUT/verify_thm31_certs" --side-15-17 --method-b-bin "$OUT/method_b_table.bin"
echo "REPLAY PASS: Methods A, B and C exited 0"
