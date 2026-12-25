#!/usr/bin/env python3
"""
Methods A1 & A2:
  - Method A1: Direct recursive enumeration of OddPart(n) with Young diagram conjugate
               hook lengths h(i,j) = lambda_i - j + lambda'_j - i + 1.
  - Method A2: Independent beta-set / Maya-diagram hook-length counter (zero conjugate).

Checks (for 0 <= n <= 35):
  1. Exact agreement between Method A1 and Method A2 on EVERY individual partition and total.
  2. Total |OddPart(n)| matches Euler product prod_{m odd} (1 - q^m)^{-1}.
  3. All 100 entries of Singh-Barman Table 2 (arXiv:2404.07485v2, p. 4, 1 <= k, n <= 10).
  4. Claim (i): exact witness b(10, 13) = 5 < 6 = b(11, 13) with complete cell lists.
  5. Claim (ii): line law b(k, k+3) = 5 and b(k+1, k+3) = floor((k+3)/2) for 3 <= k <= 32,
                 plus explicit below-domain boundary checks at k = 1, 2 and ties at k = 7, 8.
  6. Claim (iii): leastness of n = 13 over all even k >= 8 and 0 <= n <= 13, n != k+1,
                  plus confirmation that excluded diagonal n = k+1 fails at k = 8, 10, 12.
"""

from __future__ import annotations

import json
import os
import sys
from collections import defaultdict
from pathlib import Path
from typing import Iterator

MAX_N = 35

# Singh-Barman (arXiv:2404.07485v2, p. 4) Table 2: rows k = 1..10, cols n = 1..10
SINGH_BARMAN_TABLE_2: dict[int, list[int]] = {
    1:  [1, 1, 2, 3, 4, 6, 8, 11, 14, 19],
    2:  [0, 1, 2, 2, 4, 6, 8, 11, 15, 20],
    3:  [0, 0, 2, 1, 2, 5, 5,  7, 11, 15],
    4:  [0, 0, 0, 2, 2, 3, 5,  5, 10, 13],
    5:  [0, 0, 0, 0, 3, 1, 3,  5,  6, 10],
    6:  [0, 0, 0, 0, 0, 3, 2,  4,  5,  7],
    7:  [0, 0, 0, 0, 0, 0, 4,  1,  4,  5],
    8:  [0, 0, 0, 0, 0, 0, 0,  4,  2,  5],
    9:  [0, 0, 0, 0, 0, 0, 0,  0,  5,  1],
    10: [0, 0, 0, 0, 0, 0, 0,  0,  0,  5],
}


def gen_odd_partitions(n: int, max_part: int | None = None) -> Iterator[tuple[int, ...]]:
    """Yield every partition of n into odd positive integers in non-increasing order."""
    if n == 0:
        yield ()
        return
    hi = n if max_part is None else min(n, max_part)
    if hi % 2 == 0:
        hi -= 1
    for p in range(hi, 0, -2):
        for rest in gen_odd_partitions(n - p, p):
            yield (p,) + rest


def hooks_young_diagram(lam: tuple[int, ...]) -> list[tuple[int, int, int]]:
    """Method A1: literal Young diagram conjugate and h(i, j) = lam_i - j + lam'_j - i + 1."""
    if not lam:
        return []
    width = lam[0]
    conj = [0] * (width + 1)  # 1-indexed columns
    for row_len in lam:
        for j in range(1, row_len + 1):
            conj[j] += 1
    cells: list[tuple[int, int, int]] = []
    for i, row_len in enumerate(lam, start=1):
        for j in range(1, row_len + 1):
            h = (row_len - j) + (conj[j] - i) + 1
            cells.append((i, j, h))
    return cells


def hooks_beta_set(lam: tuple[int, ...]) -> dict[int, int]:
    """Method A2: beta-set / Maya-diagram hook counter (no conjugate diagram)."""
    ell = len(lam)
    if ell == 0:
        return {}
    betas = [lam[idx] + ell - (idx + 1) for idx in range(ell)]
    mask = 0
    for b in betas:
        mask |= 1 << b
    counts: dict[int, int] = defaultdict(int)
    for b in betas:
        for g in range(b):
            if not ((mask >> g) & 1):
                counts[b - g] += 1
    return dict(counts)


def euler_odd_counts(max_n: int) -> list[int]:
    dp = [0] * (max_n + 1)
    dp[0] = 1
    for m in range(1, max_n + 1, 2):
        for s in range(m, max_n + 1):
            dp[s] += dp[s - m]
    return dp


def main() -> int:
    out_dir = Path(
        os.environ.get(
            "REPLAY_OUT_DIR",
            "replay-out",
        )
    )
    out_dir.mkdir(parents=True, exist_ok=True)

    euler = euler_odd_counts(MAX_N)
    # b[k][n] for 1 <= k <= MAX_N, 0 <= n <= MAX_N
    b_a1: list[list[int]] = [[0] * (MAX_N + 1) for _ in range(MAX_N + 2)]
    b_a2: list[list[int]] = [[0] * (MAX_N + 1) for _ in range(MAX_N + 2)]

    witness_10: list[tuple[tuple[int, ...], tuple[int, int]]] = []
    witness_11: list[tuple[tuple[int, ...], tuple[int, int]]] = []

    total_partitions = 0
    for n in range(MAX_N + 1):
        pcount = 0
        for lam in gen_odd_partitions(n):
            pcount += 1
            # Method A1
            cells = hooks_young_diagram(lam)
            c1: dict[int, int] = defaultdict(int)
            for i, j, h in cells:
                c1[h] += 1
                b_a1[h][n] += 1
                if n == 13 and h == 10:
                    witness_10.append((lam, (i, j)))
                if n == 13 and h == 11:
                    witness_11.append((lam, (i, j)))
            # Method A2
            c2 = hooks_beta_set(lam)
            if dict(c1) != c2:
                print(f"FAIL: A1 vs A2 mismatch on partition {lam}: {dict(c1)} != {c2}", file=sys.stderr)
                return 1
            for h, cnt in c2.items():
                b_a2[h][n] += cnt
        total_partitions += pcount
        if pcount != euler[n]:
            print(f"FAIL: |OddPart({n})| = {pcount} != Euler {euler[n]}", file=sys.stderr)
            return 1

    assert b_a1 == b_a2, "Global A1 vs A2 table mismatch"
    print(f"[PASS] Methods A1 (Young diagram) & A2 (beta-set) agree on all {total_partitions} odd-part partitions for 0 <= n <= {MAX_N}.")

    # Check Singh-Barman Table 2
    for k, row in SINGH_BARMAN_TABLE_2.items():
        for n_idx, expected in enumerate(row, start=1):
            got = b_a1[k][n_idx]
            if got != expected:
                print(f"FAIL: Singh-Barman Table 2 mismatch at (k={k}, n={n_idx}): got {got}, expected {expected}", file=sys.stderr)
                return 1
    print("[PASS] All 100 entries of Singh-Barman Table 2 (1 <= k, n <= 10) match exactly.")

    # Claim (i): witness at (10, 13)
    expected_w10 = {
        ((13,), (1, 4)),
        ((1,) * 13, (4, 1)),
        ((11, 1, 1), (1, 2)),
        ((3,) + (1,) * 10, (2, 1)),
        ((3, 3) + (1,) * 7, (2, 1)),
    }
    expected_w11 = {
        ((13,), (1, 3)),
        ((1,) * 13, (3, 1)),
        ((9, 3, 1), (1, 1)),
        ((7, 3, 1, 1, 1), (1, 1)),
        ((5, 3, 1, 1, 1, 1, 1), (1, 1)),
        ((3, 3, 1, 1, 1, 1, 1, 1, 1), (1, 1)),
    }
    if len(witness_10) != 5 or set(witness_10) != expected_w10:
        print(f"FAIL: Witness k=10 cell list mismatch: {witness_10}", file=sys.stderr)
        return 1
    if len(witness_11) != 6 or set(witness_11) != expected_w11:
        print(f"FAIL: Witness k=11 cell list mismatch: {witness_11}", file=sys.stderr)
        return 1
    assert b_a1[10][13] == 5 and b_a1[11][13] == 6
    print("[PASS] Claim (i): b(10, 13) = 5 < 6 = b(11, 13), exact cell lists verified (5 and 6 cells).")

    # Claim (ii): line law for 3 <= k <= 32, plus below-domain boundaries k = 1, 2
    assert b_a1[1][4] == 3 and b_a1[2][5] == 4, "Unexpected below-domain values"
    for k in range(3, MAX_N - 2):
        bk = b_a1[k][k + 3]
        bk1 = b_a1[k + 1][k + 3]
        if bk != 5 or bk1 != (k + 3) // 2:
            print(f"FAIL: Claim (ii) mismatch at k={k}: b({k},{k+3})={bk}, b({k+1},{k+3})={bk1}", file=sys.stderr)
            return 1
    assert b_a1[7][10] == b_a1[8][10] == 5
    assert b_a1[8][11] == b_a1[9][11] == 5
    assert b_a1[9][12] == 5 < 6 == b_a1[10][12]
    print(f"[PASS] Claim (ii): b(k, k+3) = 5 and b(k+1, k+3) = floor((k+3)/2) for all 3 <= k <= {MAX_N - 3}; below-domain k=1,2 fail law (3, 4 != 5); ties at k=7,8; first odd failure k=9.")

    # Claim (iii): leastness n = 13 for all even k >= 8
    for k in range(8, 16, 2):
        for n in range(0, 14):
            diff = b_a1[k][n] - b_a1[k + 1][n]
            if n == k + 1:
                if diff >= 0:
                    print(f"FAIL: expected excluded n=k+1 to fail at (k={k}, n={n}), got diff={diff}", file=sys.stderr)
                    return 1
            elif (k, n) == (10, 13):
                if diff != -1:
                    print(f"FAIL: expected D(10,13) = -1, got {diff}", file=sys.stderr)
                    return 1
            else:
                if diff < 0:
                    print(f"FAIL: unexpected failure at (k={k}, n={n}), D={diff}", file=sys.stderr)
                    return 1
    print("[PASS] Claim (iii): n = 13 is the unique least permitted failure over all even k >= 8 and 0 <= n <= 13; excluded diagonal n=k+1 fails at k=8,10,12.")

    # Export table for downstream cross-triangulation with Methods B and C
    payload = {
        "max_n": MAX_N,
        "total_partitions": total_partitions,
        "b_table": {str(k): b_a1[k][: MAX_N + 1] for k in range(1, MAX_N + 1)},
    }
    out_file = out_dir.joinpath("diagrams_n35.json")
    out_file.write_text(json.dumps(payload, indent=2))
    print(f"[INFO] Wrote cross-check table to {out_file}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
