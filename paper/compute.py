"""Recompute the generated tables and values without manuscript data.

Run python3 compute.py beside ouropen_emit.py in an isolated directory to
write numbers.json for the generated macros. The certificate checks use
exact integers. The asymptotic comparisons use floating point. Separate
programs supply the side thresholds and verifier statistics.
The helper functions reproduce the manuscript's exact hook-length tables; the
Section 1 functions match the box, with assertions in run_witness_box().
"""

# Standard Library
import math

# First Party
from ouropen_emit import Emitter


# --- Section 1 witness box ---
def odd_parts(n, m=None):
  if n == 0: return [[]]
  m = n if m is None else min(n, m)
  return [[a]+p for a in range(m if m%2 else m-1,0,-2)
          for p in odd_parts(n-a, a)]
def b(k, n):
  return sum(sum((p[i]-j)+(sum(x>=j for x in p)-i)==k
    for i in range(len(p)) for j in range(1, p[i]+1))
    for p in odd_parts(n))


def run_witness_box():
    """Execute the asserts printed in the Section 1 box."""
    assert (b(10,13), b(11,13)) == (5, 6)
    assert all((b(k,k+3), b(k+1,k+3)) == (5, (k+3)//2)
               for k in range(3, 18))
    return True


# --- Exact helpers for odd-part hook counts and generating series ---
def odd_parts_enum(n: int, m: int | None = None) -> list[list[int]]:
    if n == 0:
        return [[]]
    m = n if m is None else min(n, m)
    start = m if (m % 2 == 1) else m - 1
    out: list[list[int]] = []
    for a in range(start, 0, -2):
        for p in odd_parts_enum(n - a, a):
            out.append([a] + p)
    return out


def b_direct(k: int, n: int) -> int:
    if n > 20:
        Rk = R_series(k, n)
        q = q_pentagonal(n)
        return sum(Rk[j] * q[n - j] for j in range(n + 1))
    total = 0
    for p in odd_parts_enum(n):
        for i in range(len(p)):
            for j in range(1, p[i] + 1):
                arm = p[i] - j
                leg = len([x for x in p if x >= j]) - (i + 1)
                if arm + leg + 1 == k:
                    total += 1
    return total


def mul_1_minus(y: list[int], a: int) -> None:
    for n in range(len(y) - 1, a - 1, -1):
        y[n] -= y[n - a]


def div_1_minus(y: list[int], a: int) -> None:
    for n in range(a, len(y)):
        y[n] += y[n - a]


_G_CACHE: dict[tuple[int, int, int], list[int]] = {}


def G_t(a: int, b: int, max_m: int) -> list[int]:
    """Gaussian binomial coefficient [a+b choose a]_t truncated to degree max_m (t = q^2)."""
    if max_m < 0:
        return []
    if a > b:
        a, b = b, a
    key = (a, b, max_m)
    if key in _G_CACHE:
        return _G_CACHE[key]
    deg = min(a * b, max_m)
    y = [0] * (deg + 1)
    y[0] = 1
    for i in range(1, a + 1):
        mul_1_minus(y, b + i)
        div_1_minus(y, i)
    _G_CACHE[key] = y
    return y


_R_CACHE: dict[tuple[int, int], list[int]] = {}


def R_series(H: int, N: int) -> list[int]:
    """Exact coefficients [q^0 .. q^N] of R_H(q) = B_H(q) / P(q), factored in t = q^2."""
    key = (H, N)
    if key in _R_CACHE:
        return _R_CACHE[key]
    out_even = [0] * (N // 2 + 1)
    out_odd = [0] * ((N - 1) // 2 + 1)
    for A in range(H):
        h = H - 1 - A
        d = A // 2
        m0 = 1 if (A % 2 == 0) else 3
        min_shift = 2 * d + m0 * (h + 1)
        if min_shift > N:
            continue
        rem_max = (N - min_shift) // 2
        ev = [0] * (rem_max + 1)
        od = [0] * (rem_max + 1)
        has_ev = False
        has_od = False
        base_e = (min_shift + (min_shift % 2)) // 2
        base_o = (min_shift + (1 - min_shift % 2) - 1) // 2
        for r in range(d + 1):
            shift = 2 * d + r * (r - 1) + m0 * (h + 1 + r)
            if shift > N:
                continue
            rem_t = (N - shift) // 2
            G_r = G_t(r, d - r, rem_t)
            y = G_r + [0] * (rem_t + 1 - len(G_r))
            div_1_minus(y, h + 1 + r)
            if shift % 2 == 0:
                has_ev = True
                tgt = ev
                off = shift // 2 - base_e
            else:
                has_od = True
                tgt = od
                off = (shift - 1) // 2 - base_o
            if r % 2 == 1:
                for m, v in enumerate(y):
                    tgt[off + m] -= v
            else:
                for m, v in enumerate(y):
                    tgt[off + m] += v
        if has_ev:
            ev = ev[: N // 2 - base_e + 1]
            for i in range(1, d + 1):
                mul_1_minus(ev, h + i)
                div_1_minus(ev, i)
            for m, v in enumerate(ev):
                out_even[base_e + m] += v
        if has_od:
            od = od[: (N - 1) // 2 - base_o + 1]
            for i in range(1, d + 1):
                mul_1_minus(od, h + i)
                div_1_minus(od, i)
            for m, v in enumerate(od):
                out_odd[base_o + m] += v
    out = [0] * (N + 1)
    for m, v in enumerate(out_even):
        out[2 * m] = v
    for m, v in enumerate(out_odd):
        out[2 * m + 1] = v
    _R_CACHE[key] = out
    return out


_CERT_CACHE: dict[int, tuple[int, int, int, int, int, int, int]] = {}


def kernel_cert_row(k: int, u: int, a_bound: int,
                    t_a: int) -> tuple[int, int, int, int, int, int, int]:
    """Check selected absorption conditions on a finite prefix.

    F' = (R_k - R_{k+1}) / prod_{odd a < u} (1 - q^a), the series that `checkBandCert`
    builds (the base set S_0 and the chain of added parts only split this product).
    Returns (c_max, cnt, A_mass, e_plus_u, min over even s in [e + u, N] of F'(s), N, ok),
    where N = 3 * (k + 1 + u). For the supplied triple (u, A, T_A), ok checks
    that the negative indices are odd, start at e = k + 1 and lie below e + u,
    and that the observed negative mass equals A. Through N it also checks
    F'(s) >= A for even s >= e + u and for all s >= T_A, and nonnegativity
    outside the negative set. Lean requires mass at most A and also checks
    certificate fields and prefix conditions omitted here, including the
    signs of D in checkDPrefix. The cache is keyed only by k and assumes
    one fixed triple per k.
    """
    if k in _CERT_CACHE:
        return _CERT_CACHE[k]
    e0 = k + 1
    N = 3 * (e0 + u)
    Rk = R_series(k, N)
    Rk1 = R_series(k + 1, N)
    F = [Rk[n] - Rk1[n] for n in range(N + 1)]
    for a in range(1, u, 2):
        div_1_minus(F, a)
    neg = [n for n in range(N + 1) if F[n] < 0]
    A_mass = sum(-F[n] for n in neg)
    eu = min(neg) + u
    min_even = min(F[s] for s in range(eu, N + 1) if s % 2 == 0)
    ok = (min(neg) == e0 and max(neg) < eu and all(r % 2 == 1 for r in neg)
          and A_mass == a_bound and min_even >= a_bound
          and all(F[s] >= a_bound for s in range(t_a, N + 1))
          and all(F[s] >= 0 for s in range(N + 1) if s not in neg))
    D = list(F)
    for a in range(u, N + 1, 2):
        div_1_minus(D, a)
    fails = [n - k for n in range(k + 2, N + 1) if D[n] < 0]
    cmax = max(fails) if fails else len(fails)
    res = (cmax, len(fails), A_mass, eu, min_even, N, int(ok))
    _CERT_CACHE[k] = res
    return res


def C_oeis_terms(N: int) -> list[int]:
    C = [0] * (N + 1)
    for m in range(1, N + 1):
        r = 0
        while m * (2 * r + 1) <= N:
            C[m * (2 * r + 1)] += 1
            r += 1
    for i in range(1, N // 2 + 1):
        div_1_minus(C, 2 * i)
    return C


_Q_CACHE: dict[int, list[int]] = {}


def q_pentagonal(N: int) -> list[int]:
    if N in _Q_CACHE:
        return _Q_CACHE[N]
    gp: list[int] = []
    gn: list[int] = []
    k = 1
    while True:
        g1 = k * (3 * k - 1) // 2
        g2 = k * (3 * k + 1) // 2
        if g1 > N:
            break
        tgt = gp if (k % 2 == 1) else gn
        tgt.append(g1)
        if g2 <= N:
            tgt.append(g2)
        k += 1
    rhs = [0] * (N + 1)
    rhs[0] = 1
    for g in gp:
        if 2 * g <= N:
            rhs[2 * g] = -1
    for g in gn:
        if 2 * g <= N:
            rhs[2 * g] = 1
    q = [0] * (N + 1)
    q[0] = 1
    ip = 0
    in_ = 0
    lp, ln = len(gp), len(gn)
    for n in range(1, N + 1):
        while ip < lp and gp[ip] <= n:
            ip += 1
        while in_ < ln and gn[in_] <= n:
            in_ += 1
        s = rhs[n]
        for j in range(ip):
            s += q[n - gp[j]]
        for j in range(in_):
            s -= q[n - gn[j]]
        q[n] = s
    _Q_CACHE[N] = q
    return q


def _R_rat(H: int) -> dict[int, list[int]]:
    by_den: dict[int, list[int]] = {}
    for A in range(H):
        h = H - 1 - A
        d = A // 2
        m0 = 1 if (A % 2 == 0) else 3
        maxdeg = 2 * h * d + 2 * d * d + 2 * d + m0 * (h + 1 + d) + 2
        G_hd = [0] * (maxdeg + 1)
        G_hd[0] = 1
        for i in range(1, d + 1):
            mul_1_minus(G_hd, 2 * (h + i))
            div_1_minus(G_hd, 2 * i)
        for r in range(d + 1):
            shift = 2 * d + r * (r - 1) + m0 * (h + 1 + r)
            den = 2 * (h + 1 + r)
            y = [0] * (maxdeg + 1)
            for idx in range(len(G_hd) - shift):
                y[idx + shift] = G_hd[idx]
            for i in range(1, r + 1):
                mul_1_minus(y, 2 * (d - r + i))
                div_1_minus(y, 2 * i)
            while y and y[-1] == 0:
                y.pop()
            acc = by_den.setdefault(den, [])
            if len(acc) < len(y):
                acc.extend([0] * (len(y) - len(acc)))
            sgn = -1 if (r % 2 == 1) else 1
            for idx, v in enumerate(y):
                acc[idx] += sgn * v
    return by_den


_Q_DEN_CACHE: dict[int, list[int]] = {}


def D_diff_from_q(k: int, q_arr: list[int], N: int) -> list[int]:
    rk = _R_rat(k)
    rk1 = _R_rat(k + 1)
    by_den: dict[int, list[int]] = {}
    for den in set(rk) | set(rk1):
        p1 = rk.get(den, [])
        p2 = rk1.get(den, [])
        m = max(len(p1), len(p2))
        diff = [(p1[i] if i < len(p1) else 0) - (p2[i] if i < len(p2) else 0) for i in range(m)]
        while diff and diff[-1] == 0:
            diff.pop()
        if diff:
            by_den[den] = diff
    H0: dict[int, int] = {}
    rems: dict[int, list[tuple[int, int]]] = {}
    for den, poly in by_den.items():
        p = list(poly)
        for m in range(len(p) - 1, den - 1, -1):
            c = p[m]
            if c:
                H0[m - den] = H0.get(m - den, 0) - c
                p[m - den] += c
                p[m] = 0
        rem = [(i, p[i]) for i in range(min(len(p), den)) if p[i] != 0]
        if rem:
            rems[den] = rem
    total = [0] * (N + 1)
    for deg, c in H0.items():
        if c == 0 or deg > N:
            continue
        if c == 1:
            for n in range(deg, N + 1):
                total[n] += q_arr[n - deg]
        elif c == -1:
            for n in range(deg, N + 1):
                total[n] -= q_arr[n - deg]
        else:
            for n in range(deg, N + 1):
                total[n] += c * q_arr[n - deg]
    for den, rem in rems.items():
        qd = _Q_DEN_CACHE.get(den)
        if qd is None or len(qd) <= N:
            qd = list(q_arr[: N + 1])
            div_1_minus(qd, den)
            _Q_DEN_CACHE[den] = qd
        for deg, c in rem:
            if deg > N:
                continue
            if c == 1:
                for n in range(deg, N + 1):
                    total[n] += qd[n - deg]
            elif c == -1:
                for n in range(deg, N + 1):
                    total[n] -= qd[n - deg]
            else:
                for n in range(deg, N + 1):
                    total[n] += c * qd[n - deg]
    return total


def odd_threshold(k_odd: int, q_arr: list[int]) -> tuple[int, int]:
    """Estimate the near endpoint and crossing for k in {3,5,7,9,11,13}.

    The finite prefix must reach the crossing and contain a near failure.
    The first component uses offsets below 30 and before the candidate
    crossing. Certifying the tail requires a separate argument.
    """
    nmax = min(len(q_arr) - 1, int(1.03 * (math.pi ** 2 / 12.0) * (k_odd ** 3) * (k_odd + 1)) + 120)
    D = D_diff_from_q(k_odd, q_arr, nmax)
    last_nonneg = max(n for n in range(nmax + 1) if D[n] >= 0)
    Nstar = last_nonneg + 1
    near_fails = [n - k_odd for n in range(k_odd + 1, min(Nstar, k_odd + 30)) if D[n] < 0]
    return (max(near_fails), Nstar)



# --- Manuscript value emission ---
def even_ks(lo, hi):
    """Return lo, lo + 2, ... through hi. Callers here start at even lo."""
    return list(range(lo, hi + 1, 2))


def tau(m):
    """Number of divisors of m."""
    return len([d for d in range(1, m + 1) if m % d == 0])


def sigma(m):
    """Sum of divisors of m."""
    return sum(d for d in range(1, m + 1) if m % d == 0)


def emit_core(e):
    """Witness, line, minimality table and q(13)."""
    e.check('witness_box_asserts', run_witness_box())
    n0 = 13
    e.check('witness_b10_13', b_direct(n0 - 3, n0) == 5 and b_direct(n0 - 2, n0) == 6)
    e.emit('q13', len(odd_parts_enum(n0)), note='q(13), odd-part partitions of 13')
    rows = []
    pairs = [(k, n) for k in even_ks(8, n0) for n in range(k + 1, n0 + 1)
             if n != k + 1]
    for k, n in pairs:
        bk, bk1 = b_direct(k, n), b_direct(k + 1, n)
        d = bk - bk1
        if d > 0:
            tag = f'$+{d}$ (holds)'
        elif d == 0:
            tag = '$0$ (tie)'
        else:
            tag = f'${d}$ (\\textbf{{least failure}})'
        rows.append(f'$({k},{n})$ & ${n - k}$ & ${bk}$ & ${bk1}$ & {tag} \\\\')
    e.check('least_pairs_count', len(pairs) == 6)
    e.check('least_unique_fail',
            [(k, n) for k, n in pairs if b_direct(k, n) < b_direct(k + 1, n)]
            == [(n0 - 3, n0)])
    e.emit_table('least_rows', '\n'.join(rows))
    # Qu--Zang's explicit odd-k failure (their Theorem 1.4).
    n82 = 2 * 41
    b3, b4 = b_direct(3, n82), b_direct(4, n82)
    e.check('qz_b3_82_fails', b3 < b4)
    e.emit('qz_b3_82', b3, note='b(3,82), recomputed (Qu--Zang Theorem 1.4)')
    e.emit('qz_b4_82', b4, note='b(4,82), recomputed (Qu--Zang Theorem 1.4)')
    # Total number of odd-part partitions enumerated for 0 <= n <= 35.
    nmax = e.emit('enum_nmax', 35, note='input_param: largest n enumerated by replay/verify_diagrams.py')
    e.emit('enum_total', sum(len(odd_parts_enum(n)) for n in range(nmax + 1)),
           note='sum of q(n) over 0 <= n <= 35')


# Parameters (u, A, T_A) of the 27 kernel certificates cert8, ..., cert60 (BandCert fields
# u, A, TA in Certs1.lean, Certs2.lean and Cert30.lean, ..., Cert60.lean), transcribed as given
# witnesses. None of the three is derived here: compute.py takes u and T_A as inputs, compares A
# with the negative mass it computes from u, and tests the inequalities on the finite prefix
# s <= 3 (e + u). The other columns of Table 2 are computed from the given u.
KCERT = {
    8: (11, 3, 14), 10: (11, 6, 18), 12: (11, 12, 26), 14: (13, 22, 32),
    16: (15, 44, 38), 18: (17, 85, 44), 20: (21, 150, 48), 22: (25, 272, 54),
    24: (29, 506, 60), 26: (35, 922, 66), 28: (39, 1680, 74), 30: (45, 3054, 80),
    32: (49, 5554, 88), 34: (53, 9967, 96), 36: (61, 17971, 104), 38: (65, 32051, 112),
    40: (71, 57440, 120), 42: (79, 102364, 128), 44: (85, 181728, 136),
    46: (91, 322007, 146), 48: (97, 569226, 154), 50: (105, 1003626, 164),
    52: (111, 1762405, 174), 54: (119, 3101929, 182), 56: (127, 5434515, 192),
    58: (135, 9516593, 202), 60: (145, 16584409, 212),
}

# Base sets S_0 of the same certificates (BandCert field base), transcribed: {1, 3, 5, 7} at
# k = 8 and the element added at each later k where the base grows.
KBASE_START = (1, 3, 5, 7)
KBASE_ADD = {18: 15, 22: 21, 28: 35, 30: 9, 32: 45, 38: 63, 52: 105}


def kernel_base(k: int) -> list[int]:
    return sorted(KBASE_START + tuple(a for k1, a in KBASE_ADD.items() if k1 <= k))


def emit_kernel_bases(e, ks):
    """Caption phrase for the base sets S_0 and their lcm K, from the transcribed table."""
    lcms = {k: math.lcm(*kernel_base(k)) for k in ks}
    e.check('kcert_base_ok', all(
        a % 2 == 1 and a < KCERT[k][0] and lcms[k] % a == 0
        for k in ks for a in kernel_base(k)))
    adds = sorted(KBASE_ADD.items())
    first_add = adds[0][0]
    start = ', '.join(str(a) for a in KBASE_START)
    parts = [f'${a}$ for $k \\ge {k1}$' for k1, a in adds]
    tail = ', '.join(parts[:-1]) + ' and ' + parts[-1]
    tex = (f'$\\{{{start}\\}}$ for $k \\le {first_add - 2}$, with ' +
           tail.replace(f'${adds[0][1]}$ for', f'${adds[0][1]}$ added for', 1))
    e.emit('kcert_bases', tex.replace('$', '').replace('\\', ''), tex=tex,
           note='base sets S_0 of the kernel certificates')
    groups = {}
    for k in ks:
        groups.setdefault(lcms[k], []).append(k)
    e.check('kcert_K_two_groups', len(groups) == 2)
    (K1, g1), (K2, g2) = sorted(groups.items())
    e.check('kcert_K_split', max(g1) < min(g2))
    ktex = f'$K = {K1}$ for $k \\le {max(g1)}$ and ${K2}$ for $k \\ge {min(g2)}$'
    e.emit('kcert_K', ktex.replace('$', '').replace('\\', ''), tex=ktex,
           note='lcm K of the kernel base sets')


# Method C (verify_thm31_certs.c) adds the small odd parts through 19 at k = 18 (u = 21);
# the tight-case remark of Section 4 uses this parametrization, not the kernel's.
METHOD_C_THRU_18 = 19


def emit_bands(e):
    """Certificate table (kernel parameters), failure totals and the k = 18 remark."""
    ks = even_ks(8, 60)
    e.check('kcert_keys', sorted(KCERT) == ks)
    metrics = {k: kernel_cert_row(k, *KCERT[k]) for k in ks}
    emit_kernel_bases(e, ks)
    for k, (cm, cnt, a_mass, eu, mn, _, ok) in metrics.items():
        e.check(f'cert_ok_{k}', ok == 1 and mn >= a_mass
                and (cnt == 0 or cnt == (cm - 1) // 2))
    half = (len(ks) + 1) // 2
    left, right = ks[:half], ks[half:]

    def cells(k):
        cm, cnt, a_mass, eu, mn, _, _ = metrics[k]
        return [k, cm, cnt, KCERT[k][0], a_mass, eu, mn]

    rows = []
    for i, kl in enumerate(left):
        line = ' & '.join(str(x) for x in cells(kl))
        if i < len(right):
            line += ' & ' + ' & '.join(str(x) for x in cells(right[i]))
        else:
            line += ' & ' * 7
        rows.append(line + ' \\\\')
    e.emit_table('cert_rows', '\n'.join(rows))
    e.emit('n_bands', len(ks), note='number of even k in [8, 60]')
    window = [k for k in ks if k <= 20]
    counts = [metrics[k][1] for k in window]
    e.emit('qz_failures', sum(counts), note='failures with 8 <= k <= 20')
    e.emit('qz_counts', ' + '.join(str(c) for c in counts),
           note='per-k failure counts for k = 8, ..., 20')
    e.emit('qz_ks', ', '.join(str(k) for k in window), note='k = 8, 10, ..., 20')
    e.emit('total_failures', sum(m[1] for m in metrics.values()),
           note='failures over all 27 bands')
    e.emit('cmax60', metrics[ks[-1]][0], note='c_max(60)', auxiliary=True)
    ratios = {k: metrics[k][4] / metrics[k][2] for k in ks}
    k_close = min(ratios, key=ratios.get)
    e.emit('kc_close_k', k_close, note='kernel row with the least min F prime / A')
    e.emit('kc_close_A', metrics[k_close][2], note='A at that row')
    e.emit('kc_close_min', metrics[k_close][4], note='min F prime over even s at that row')
    e.emit('kc18_A', KCERT[18][1], note='kernel A of cert18')
    e.emit('kc18_eu', metrics[18][3], note='kernel e + u of cert18')
    e.emit('kc18_min', metrics[18][4], note='min F prime over even s, kernel cert18 prefix')
    # Tight case k = 18.
    k18 = 18
    t18 = METHOD_C_THRU_18
    big = 60
    rk, rk1 = R_series(k18, big), R_series(k18 + 1, big)
    f = [rk[n] - rk1[n] for n in range(big + 1)]
    for a in range(1, t18 + 1, 2):
        div_1_minus(f, a)
    neg = [n for n in range(big + 1) if f[n] < 0]
    u = t18 + 2
    eu = min(neg) + u
    mn = min(f[s] for s in range(eu, big + 1))
    s0 = min(s for s in range(eu, big + 1) if f[s] == mn)
    dser = list(f)
    for a in range(u, big + 1, 2):
        div_1_minus(dser, a)
    a_mass = -sum(f[r] for r in neg)
    e.check('k18_equality', a_mass == mn)
    e.check('k18_parity', all(r % 2 == 1 for r in neg) and s0 % 2 == 1)
    e.emit('k18_thru', t18, note='input_param: Method C adds the small odd parts through 19 at k = 18')
    e.emit('k18_u', u, note='input_param: Method C u = through + 2 at k = 18')
    e.emit('k18_negset', ', '.join(str(r) for r in neg), note='negative index set at k = 18')
    e.emit('k18_coeffs', ', '.join(str(f[r]) for r in neg), note='negative coefficients at k = 18')
    e.emit('k18_mass', a_mass, note='total negative mass A at k = 18')
    e.emit('k18_eu', eu, note='e + u at k = 18')
    e.emit('k18_s0', s0, note='argmin of F prime past e + u at k = 18')
    adds = [(r, s0 - r) for r in range(s0) if f[r] > 0 and (s0 - r) >= u
            and (s0 - r) % 2 == 1 and s0 - r < 2 * u]
    e.check('k18_two_pairs', len(adds) == 2 and f[adds[0][0]] == f[adds[1][0]])
    e.emit('k18_pair_r1', adds[1][0], note='first restored pair, residue')
    e.emit('k18_pair_p1', adds[1][1], note='first restored pair, omitted part')
    e.emit('k18_pair_r2', adds[0][0], note='second restored pair, residue')
    e.emit('k18_pair_p2', adds[0][1], note='second restored pair, omitted part')
    e.emit('k18_pair_val', f[adds[0][0]], note="F' value of each restored pair")
    e.check('k18_restore', dser[s0] == mn + 2 * f[adds[0][0]])
    e.emit('k18_restore', dser[s0], note='D(18, 41)')


def emit_compd(e):
    """Divisor constants of the c >= 664 argument."""
    mult = 8
    j0 = e.emit('compD_j0', mult * mult, note='input_param: 8 squared, the threshold of the divisor-pairing bound')
    e.emit('compD_jhead', j0 - 1, note='last j of the finite divisor head')
    e.check('compD_tail_sample', all(mult * tau(j) <= sigma(j) for j in range(j0, 4 * j0)))
    head = sum(max(0, mult * tau(j) - sigma(j)) for j in range(1, j0))
    e.emit('compD_sum', head, note='sum of positive 8 tau(j) - sigma(j), j <= 63')
    s0 = min(s for s in range(1, 10 * head) if 5 * (s + head) < mult * s)
    e.emit('compD_s0', s0, note='least s with 5(s + 199) < 8s')
    e.emit('compD_spb', s0 + head, note='s0 + 199')
    e.emit('compD_lhs', 5 * (s0 + head), note='5 (s0 + 199)')
    e.emit('compD_rhs', mult * s0, note='8 s0')
    e.emit('compD_c0', 2 * s0, note='complement cutoff 2 s0')
    e.emit('compD_c1', 2 * s0 - 1, note='largest odd complement of the finite join')
    e.emit('compD_c2', 2 * s0 - 2, note='largest even complement of the finite join')
    kc = e.emit('compD_kc', 19, note='input_param: upper limit of the kernel theorem compD_endpoint_le19')
    e.emit('compD_kc1', kc + 1, note='first complement of the remaining kernel block (compD_endpoint)')
    e.emit('compD_ext_count', (2 * s0 - 1) - kc, note='number of endpoint signs 20 <= c <= 663, proved in the kernel by compD_endpoint; '
                'verify_marked_positive.c checks 1 <= c <= 663 separately')
    # The small endpoints c <= 19 of the finite join, re-checked here by a separate
    # computation: D(c, 2c) >= 0 for even
    # 2 <= c <= 18 by literal hook enumeration (the witness-box b), and D(20, 20 + c) < 0 for
    # odd c <= 19 through the marked-row series.
    evens = list(range(2, 19, 2))
    margins = [b(c, 2 * c) - b(c + 1, 2 * c) for c in evens]
    e.check('compD_even_small', all(m >= 0 for m in margins))
    e.emit('compD_even_small_margins', ', '.join(str(m) for m in margins),
           note='D(c, 2c) for c = 2, 4, ..., 18, literal enumeration')
    e.emit('compD_even_small_max', evens[-1], note='largest small even endpoint re-checked')
    e.check('compD_odd_small', all(b_direct(20, 20 + c) < b_direct(21, 20 + c)
                                   for c in range(1, 20, 2)))
    terms = C_oeis_terms(15)[1:]
    e.emit('a090868_n', len(terms), note='number of A090868 terms printed')
    e.emit('a090868_terms', ', '.join(str(x) for x in terms), note='C(1), ..., C(15)')


def emit_odd(e):
    """Odd-k negative sets, the Dong--Ji ratio floor and Table 3."""
    n_hi = e.emit('odd_prefix', 30000, note='input_param: exact prefix of the odd-k theorem')
    jmax = e.emit('dj_jmax', 4000, note='input_param: truncation of the ratio sum')
    cconst = e.emit('odd_C', 190, note='input_param: constant C of the 315-period majorant')
    q = q_pentagonal(n_hi)
    e.check('q13_pentagonal', q[13] == len(odd_parts_enum(13)))
    floor_ratio = sum(q[n_hi - j] for j in range(jmax + 1)) // q[n_hi]
    e.check('dj_floor_exceeds_C', floor_ratio > cconst)
    e.emit('dj_floor', floor_ratio, note='floor of sum_{j <= 4000} q(30000 - j)/q(30000)')
    e.check('logconcave_prefix', all(q[s] * q[s] >= q[s - 1] * q[s + 1]
                                     for s in range(33, n_hi)))
    e.check('logconcave_sharp_32', q[32] * q[32] < q[31] * q[33])
    e.emit('lcm_odd9', math.lcm(1, 3, 5, 7, 9), note='lcm(1, 3, 5, 7, 9)')
    prefix = [0] * (n_hi + 1)
    acc = 0
    for n in range(n_hi + 1):
        acc += q[n]
        prefix[n] = acc
    rows, pairs = [], []
    a0 = math.pi ** 2 / 12
    for k in (3, 5, 7, 9, 11, 13):
        dk = D_diff_from_q(k, q, n_hi)
        kk = k * (k + 1)
        e.check(f'majorant_prefix_{k}',
                all(2 * kk * dk[n] <= cconst * q[n] - prefix[n] for n in range(n_hi + 1)))
        neg = [n for n in range(n_hi + 1) if dk[n] < 0]
        nstar = 1 + max(n for n in range(n_hi + 1) if dk[n] >= 0)
        near = [n - k for n in neg if n < nstar]
        ccirc = max(near)
        e.check(f'odd_negset_{k}',
                near == list(range(1, ccirc + 1, 2))
                and neg == [k + c for c in near] + list(range(nstar, n_hi + 1)))
        lk = a0 * k ** 3 * (k + 1)
        two = lk * (1 - (7 / 12 + 6 / math.pi ** 2) / k ** 2)
        rows.append(f'${k}$ & ${ccirc}$ & ${nstar}$ & ${lk:.2f}$ & ${two:.2f}$ & '
                    f'${nstar / lk:.5f}$ \\\\')
        pairs.append(f'$({ccirc}, {nstar})$')
        if k == 13:
            e.emit('nstar13', nstar, note='N*(13)')
            e.emit('two13', f'{two:.2f}', note='two-term asymptotic at k = 13')
    e.emit_table('odd_rows', '\n'.join(rows))
    e.emit('odd_pairs', ', '.join(pairs[:-1]) + ', and ' + pairs[-1],
           note='(c_circ(k), N*(k)) for k = 3, ..., 13')


def main() -> None:
    e = Emitter()
    emit_core(e)
    emit_bands(e)
    emit_compd(e)
    emit_odd(e)
    e.save()


if __name__ == '__main__':
    main()
