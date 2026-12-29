#!/usr/bin/env python3
"""Generate the four 300-DPI figures of the paper on odd-part hook counts.

The curves of the fixed-complement figure (b(H, H + c) and D(k, n)/q(n)) are computed here
from the marked-row generating function (Eq. (2)) in exact integer arithmetic. The certificate
rows and the odd-k thresholds are transcribed from Tables 2 and 3 and from Section 4 of the
paper. The first panel of the page-one graphic plots the two formulas of Theorem 2.
"""

from __future__ import annotations

import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch
import numpy as np

OUT_DIR = Path(__file__).resolve().parent

NAVY = "#1B365D"
DARK_NAVY = "#10233E"
GOLD = "#C5972B"
AMBER_BG = "#FDF6E7"
TINT = "#EDF2F8"
CRIMSON = "#B02A37"
TEAL = "#1F6F78"
SLATE = "#4A5568"
LIGHT_GRAY = "#CBD5E1"
WHITE = "#FFFFFF"

plt.rcParams.update({
    "font.family": "sans-serif",
    "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
    "axes.edgecolor": SLATE,
    "axes.linewidth": 0.7,
    "axes.labelcolor": DARK_NAVY,
    "xtick.color": SLATE,
    "ytick.color": SLATE,
    "text.color": DARK_NAVY,
    "figure.dpi": 300,
    "savefig.dpi": 300,
})


def mul_1_minus(y: list[int], a: int) -> None:
    for n in range(len(y) - 1, a - 1, -1):
        y[n] -= y[n - a]


def div_1_minus(y: list[int], a: int) -> None:
    for n in range(a, len(y)):
        y[n] += y[n - a]


def q_series(N: int) -> list[int]:
    q = [0] * (N + 1)
    q[0] = 1
    for a in range(1, N + 1, 2):
        div_1_minus(q, a)
    return q


def R_series(H: int, N: int) -> list[int]:
    out = [0] * (N + 1)
    for A in range(H):
        h = H - 1 - A
        d = A // 2
        m0 = 1 if (A % 2 == 0) else 3
        G_hd = [0] * (N + 1)
        G_hd[0] = 1
        for i in range(1, d + 1):
            mul_1_minus(G_hd, 2 * (h + i))
            div_1_minus(G_hd, 2 * i)
        for r in range(d + 1):
            shift = 2 * d + r * (r - 1) + m0 * (h + 1 + r)
            if shift > N:
                continue
            y = [0] * (N + 1)
            for n in range(shift, N + 1):
                y[n] = G_hd[n - shift]
            for i in range(1, r + 1):
                mul_1_minus(y, 2 * (d - r + i))
                div_1_minus(y, 2 * i)
            div_1_minus(y, 2 * (h + 1 + r))
            if r % 2 == 1:
                for n in range(shift, N + 1):
                    out[n] -= y[n]
            else:
                for n in range(shift, N + 1):
                    out[n] += y[n]
    return out


def b_series(H: int, N: int) -> list[int]:
    s = R_series(H, N)
    for a in range(1, N + 1, 2):
        div_1_minus(s, a)
    return s


# Kernel certificates cert8, ..., cert60: (k, c_max, cnt, u, prefix N = 3(e+u), A, e+u,
# min of F'(s) over even s in [e+u, N]), transcribed from Table 2 of the paper. There u is given
# by the Lean certificates and compute.py computes the other columns from it.
CERT_ROWS = [
    (8, 0, 0, 11, 60, 3, 20, 9),
    (10, 5, 2, 11, 66, 6, 22, 13),
    (12, 7, 3, 11, 72, 12, 24, 22),
    (14, 9, 4, 13, 84, 22, 28, 37),
    (16, 13, 6, 15, 96, 44, 32, 57),
    (18, 15, 7, 17, 108, 85, 36, 97),
    (20, 19, 9, 21, 126, 150, 42, 171),
    (22, 21, 10, 25, 144, 272, 48, 311),
    (24, 25, 12, 29, 162, 506, 54, 558),
    (26, 29, 14, 35, 186, 922, 62, 1123),
    (28, 33, 16, 39, 204, 1680, 68, 1937),
    (30, 39, 19, 45, 228, 3054, 76, 3793),
    (32, 43, 21, 49, 246, 5554, 82, 6377),
    (34, 47, 23, 53, 264, 9967, 88, 10551),
    (36, 53, 26, 61, 294, 17971, 98, 22395),
    (38, 57, 28, 65, 312, 32051, 104, 36015),
    (40, 63, 31, 71, 336, 57440, 112, 64952),
    (42, 69, 34, 79, 366, 102364, 122, 130656),
    (44, 75, 37, 85, 390, 181728, 130, 228561),
    (46, 81, 40, 91, 414, 322007, 138, 394584),
    (48, 87, 43, 97, 438, 569226, 146, 672769),
    (50, 93, 46, 105, 468, 1003626, 156, 1272790),
    (52, 99, 49, 111, 492, 1762405, 164, 2117518),
    (54, 107, 53, 119, 522, 3101929, 174, 3898833),
    (56, 113, 56, 127, 552, 5434515, 184, 7081733),
    (58, 121, 60, 135, 582, 9516593, 194, 12699935),
    (60, 129, 64, 145, 618, 16584409, 206, 25004408),
]

ODD_CERT = [
    (3, 1, 82),
    (5, 1, 587),
    (7, 1, 2202),
    (9, 5, 5908),
    (11, 7, 13009),
    (13, 9, 25122),
]
ODD_SIDE = [
    (15, 44182),
    (17, 72440),
]


# Lean coverage of the main results (trust-boundary.json).
LEAN_MAIN = (12, 13)
COMPB_LEAN = True
# Theorems compared between Challenge.lean and Solution.lean (comparator.json).
LEAN_COMPARED = 83


def make_hero() -> None:
    """1:1 print-scale Page-1 hero graphic: 6.51in x 1.72in (aspect 3.78:1), text >= 8pt."""
    fig = plt.figure(figsize=(6.51, 1.72), dpi=300)
    gs = fig.add_gridspec(1, 3, width_ratios=[1.0, 1.25, 1.0], wspace=0.40,
                          left=0.072, right=0.990, top=0.855, bottom=0.235)
    fs_t, fs_l, fs_k, fs_g = 8.6, 8.0, 8.0, 8.0

    # Panel A: the line n = k + 3 and the least failure.
    ax0 = fig.add_subplot(gs[0, 0])
    ks = np.arange(4, 22, 2)
    bk = np.full_like(ks, 5)
    bk1 = (ks + 3) // 2
    ax0.plot(ks, bk, "-o", color=NAVY, lw=1.4, ms=3.0)
    ax0.plot(ks, bk1, "-s", color=CRIMSON, lw=1.4, ms=3.0)
    ax0.fill_between(ks, bk, bk1, where=(bk1 > bk), interpolate=True, color=CRIMSON, alpha=0.14)
    ax0.text(20.6, 5.0 - 1.15, "b(k, k+3)", ha="right", va="top", fontsize=fs_g, color=NAVY)
    ax0.text(13.4, 11.6, "b(k+1, k+3)", ha="right", va="center", fontsize=fs_g, color=CRIMSON)
    ax0.scatter([10], [6], color=GOLD, edgecolor=DARK_NAVY, s=36, zorder=6, lw=0.8)
    ax0.annotate("5 < 6", xy=(10, 6), xytext=(5.0, 8.4), fontsize=fs_g, color=DARK_NAVY,
                 fontweight="bold",
                 arrowprops=dict(arrowstyle="->", color=DARK_NAVY, lw=0.75, shrinkA=1, shrinkB=2))
    ax0.set_title("A. Line n = k + 3 (Lean)", fontsize=fs_t, fontweight="bold", color=NAVY, pad=3)
    ax0.set_xlabel("Hook length k", fontsize=fs_l, labelpad=1)
    ax0.set_ylabel("Hook count", fontsize=fs_l, labelpad=1)
    ax0.set_xlim(3.2, 20.9)
    ax0.set_ylim(1.4, 13.2)
    ax0.set_xticks([4, 10, 16])
    ax0.tick_params(labelsize=fs_k, pad=1.5)
    ax0.grid(True, ls=":", lw=0.45, color=LIGHT_GRAY)

    # Panel B: the Lean-verified failure bands for even 8 <= k <= 60.
    ax1 = fig.add_subplot(gs[0, 1])
    window = [r for r in CERT_ROWS if r[0] <= 20]
    ax1.axvspan(7.2, 20.8, color=AMBER_BG, alpha=0.90, zorder=0)
    ax1.text(14.0, 40, f"{sum(r[2] for r in window)}\nfails", ha="center", va="center",
             fontsize=fs_g, color="#8A6116", fontweight="bold")
    xs_fail, ys_fail = [], []
    for k, cm, *_ in CERT_ROWS:
        for c in range(3, cm + 1, 2):
            xs_fail.append(k)
            ys_fail.append(c)
    ax1.scatter(xs_fail, ys_fail, s=3.6, color=CRIMSON, alpha=0.72, linewidths=0, zorder=2)
    kv = [r[0] for r in CERT_ROWS if r[1] > 0]
    cv = [r[1] for r in CERT_ROWS if r[1] > 0]
    ax1.plot(kv, cv, "-", color=DARK_NAVY, lw=1.3, zorder=4, label=r"$c_{\max}(k)$")
    ax1.plot([20, 60], [19, 59], "--", color=TEAL, lw=1.1, zorder=3, label="c = k - 1")
    ax1.set_title("B. Failure bands (Lean)", fontsize=fs_t, fontweight="bold", color=NAVY, pad=3)
    ax1.set_xlabel("Even hook length k", fontsize=fs_l, labelpad=1)
    ax1.set_ylabel("Offset c = n - k", fontsize=fs_l, labelpad=1)
    ax1.set_xlim(6.5, 62.5)
    ax1.set_ylim(-2, 170)
    ax1.set_xticks([8, 20, 40, 60])
    ax1.set_yticks([0, 40, 80, 120])
    ax1.tick_params(labelsize=fs_k, pad=1.5)
    leg = ax1.legend(loc="upper left", fontsize=fs_g, frameon=True, facecolor=WHITE,
                     framealpha=0.94, edgecolor=LIGHT_GRAY, handlelength=1.3, borderpad=0.25,
                     labelspacing=0.15, borderaxespad=0.3,
                     title=f"{LEAN_MAIN[0]} of {LEAN_MAIN[1]} main\nresults in Lean",
                     title_fontsize=fs_g)
    leg.get_title().set_color("#144D29")
    leg.get_title().set_fontweight("bold")
    ax1.grid(True, ls=":", lw=0.45, color=LIGHT_GRAY)

    # Panel C: odd-k last crossing against the two-term asymptotic.
    ax2 = fig.add_subplot(gs[0, 2])
    a0 = math.pi ** 2 / 12.0
    c2 = 7.0 / 12.0 + 6.0 / (math.pi ** 2)
    ks_c = np.linspace(2.8, 18.0, 200)
    ax2.plot(ks_c, 1.0 - c2 / (ks_c ** 2), "-", color=NAVY, lw=1.3)
    ax2.axhline(1.0, ls=":", color=SLATE, lw=0.8)
    x_cert = [k for k, _, _ in ODD_CERT]
    y_cert = [n / (a0 * k ** 3 * (k + 1)) for k, _, n in ODD_CERT]
    x_side = [k for k, _ in ODD_SIDE]
    y_side = [n / (a0 * k ** 3 * (k + 1)) for k, n in ODD_SIDE]
    ax2.scatter(x_cert, y_cert, s=20, color=GOLD, edgecolor=DARK_NAVY, lw=0.7, zorder=5,
                label="Theorem 12")
    ax2.scatter(x_side, y_side, s=18, marker="^", color=TEAL, edgecolor=DARK_NAVY, lw=0.6,
                zorder=5, label="side certificates")
    ax2.text(17.6, 0.957, "two-term", ha="right", va="top", fontsize=fs_g, color=NAVY)
    ax2.set_title("C. Odd-k crossing", fontsize=fs_t, fontweight="bold", color=NAVY, pad=3)
    ax2.set_xlabel("Odd hook length k", fontsize=fs_l, labelpad=1)
    ax2.set_ylabel("N*(k) / L_k", fontsize=fs_l, labelpad=1)
    ax2.set_xlim(2.2, 18.2)
    ax2.set_ylim(0.88, 1.02)
    ax2.set_xticks([3, 9, 15])
    ax2.set_yticks([0.90, 0.95, 1.00])
    ax2.tick_params(labelsize=fs_k, pad=1.5)
    ax2.legend(loc="lower right", fontsize=fs_g, frameon=True, facecolor=WHITE, framealpha=0.94,
               edgecolor=LIGHT_GRAY, handlelength=1.0, borderpad=0.22, labelspacing=0.2,
               handletextpad=0.3)
    ax2.grid(True, ls=":", lw=0.45, color=LIGHT_GRAY)

    fig.savefig(OUT_DIR / "hero_odd_part_hooks.png", dpi=300)
    plt.close(fig)


def make_architecture() -> None:
    """Section 1 proof and verification architecture diagram: 6.50in x 2.08in."""
    fig, ax = plt.subplots(figsize=(6.50, 2.08), dpi=300)
    ax.set_xlim(0, 100)
    ax.set_ylim(0, 42)
    ax.axis("off")

    def box(x, y, w, h, title, body, fc=TINT, ec=NAVY, title_color=NAVY, lw=1.0):
        p = FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.35,rounding_size=0.9",
                           facecolor=fc, edgecolor=ec, linewidth=lw)
        ax.add_patch(p)
        ax.text(x + w / 2, y + h - 0.8, title, ha="center", va="top",
                fontsize=7.0, fontweight="bold", color=title_color)
        ax.text(x + w / 2, y + h - 3.9, body, ha="center", va="top",
                fontsize=6.0, color=DARK_NAVY, linespacing=1.10)

    def arrow(x1, y1, x2, y2, color=NAVY):
        arr = FancyArrowPatch((x1, y1), (x2, y2), arrowstyle="-|>",
                              mutation_scale=9.5, linewidth=1.0, color=color, shrinkA=1, shrinkB=1)
        ax.add_patch(arr)

    green_fc, green_ec, green_tc = "#E6F4EA", "#1E6B3A", "#144D29"
    box(0.8, 11.5, 19.8, 19.0, "Definitions",
        "OddPart(n), hook h(i,j)\nb(k,n) = # k-hooks\nD(k,n) = b(k,n) - b(k+1,n)\nConjecture 1.7:\neven k >= 8, n != k+1",
        fc=TINT, ec=NAVY)
    box(24.4, 28.5, 28.4, 12.2, "Track I: Outside-Cell Geometry",
        "Lemma 14 (four regions, Lean)\nc = 2, 3 for all n >= 6\nminimality and uniqueness at 13",
        fc=green_fc, ec=green_ec, title_color=green_tc, lw=1.05)
    box(24.4, 14.8, 28.4, 12.2, "Track II: Marked-Row GF",
        "exact R_H = B_H / P\nperiodic split, Newton differences\nabsorption A <= min F' (k <= 60)",
        fc=green_fc, ec=green_ec, title_color=green_tc, lw=1.05)
    box(24.4, 1.1, 28.4, 12.2, "Track III: Companions",
        "Thms 10, 11, 13: Lean kernel\n(all 644 endpoints + Cauchy saddle)\nThm 12: certificates + Lean,\nDong-Ji log-concavity",
        fc=TINT, ec=TEAL, title_color=TEAL, lw=1.0)
    box(56.6, 22.0, 20.4, 18.7, "Pure-Kernel Lean 4",
        f"12 of 13 main results,\nLemmas 14-16, and structural\nsteps of Theorem 12\n{LEAN_COMPARED} compared theorems\n0 sorry, 0 native_decide\nstandard 3 axioms",
        fc=green_fc, ec=green_ec, title_color=green_tc, lw=1.1)
    box(56.6, 1.1, 20.4, 18.9, "Checks Outside Lean",
        "2 blind verifier runs\nC+GMP verifiers, rerun by\nthe authoring system\nhermetic compute.py\nDong-Ji log-concavity\n(Thm 12 only)",
        fc=TINT, ec=NAVY, title_color=NAVY, lw=1.0)
    box(80.6, 16.5, 18.6, 24.2, "Main Results",
        "Lean kernel (12):\nResults 1-11 and\nTheorem 13\n\nCertificates + Lean (1):\nTheorem 12\n(odd 3 <= k <= 13)",
        fc=AMBER_BG, ec=GOLD, title_color=DARK_NAVY, lw=1.1)
    box(80.6, 1.1, 18.6, 13.6, "Open Boundary",
        "far band n > 2k\nfor even k > 60;\nodd 19 <= k < k_0",
        fc="#FDECEC", ec=CRIMSON, title_color=CRIMSON, lw=1.0)

    arrow(20.8, 25.5, 24.2, 34.0, green_ec)
    arrow(20.8, 21.0, 24.2, 20.8, green_ec)
    arrow(20.8, 16.5, 24.2, 7.2, TEAL)
    arrow(53.0, 34.0, 56.4, 33.5, green_ec)
    arrow(53.0, 21.8, 56.4, 27.5, green_ec)
    arrow(53.0, 9.5, 56.4, 25.0, green_ec)
    arrow(53.0, 6.0, 56.4, 8.2, NAVY)
    arrow(77.2, 31.2, 80.4, 30.5, green_ec)
    arrow(77.2, 14.5, 80.4, 22.0, NAVY)
    arrow(77.2, 7.2, 80.4, 7.5, CRIMSON)

    fig.subplots_adjust(left=0.01, right=0.99, top=0.98, bottom=0.02)
    fig.savefig(OUT_DIR / "discovery_architecture.png", dpi=300)
    plt.close(fig)


def make_bands_and_certs() -> None:
    """Figure 2 in Section 3 compares endpoints and counts with k-1
    and shows certificate margins.
    """
    fig, (ax0, ax1) = plt.subplots(1, 2, figsize=(6.40, 2.15), dpi=300)
    fig.subplots_adjust(left=0.09, right=0.98, top=0.87, bottom=0.20, wspace=0.31)

    ks = np.array([r[0] for r in CERT_ROWS])
    cmax = np.array([r[1] for r in CERT_ROWS])
    counts = np.array([r[2] for r in CERT_ROWS])
    A_mass = np.array([r[5] for r in CERT_ROWS])
    min_av = np.array([r[7] for r in CERT_ROWS])

    # Left panel: c_max(k), k-1 bound, and failure count
    ax0.plot(ks[1:], cmax[1:], "-o", color=NAVY, lw=1.55, ms=3.2, label=r"$c_{\max}(k)$ (exact, Thm 9)")
    ax0.plot(ks, ks - 1, "--", color=TEAL, lw=1.25, label=r"$k - 1$ (Thm 11, $k \geq 20$)")
    ax0.plot(ks[1:], counts[1:], "-s", color=GOLD, lw=1.35, ms=2.8, label="Failure count per k")
    ax0.axvline(20, ls=":", color=SLATE, lw=0.9)
    ax0.annotate("k = 20:\nc_max = k - 1 = 19", xy=(20, 19), xytext=(36, 1),
                 fontsize=7.0, color=TEAL, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.18", fc=WHITE, ec="none", alpha=0.88),
                 arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.85))
    ax0.annotate("k = 60: c_max = 129\n(64 failures)", xy=(60, 129), xytext=(10, 56),
                 fontsize=7.0, color=DARK_NAVY, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.18", fc=WHITE, ec="none", alpha=0.88),
                 arrowprops=dict(arrowstyle="->", color=DARK_NAVY, lw=0.8))
    ax0.set_title("A. Exact Band Endpoint & Count", fontsize=8.3, fontweight="bold", color=NAVY, pad=4)
    ax0.set_xlabel("Even hook length k", fontsize=8.0)
    ax0.set_ylabel("Offset / count", fontsize=8.0)
    ax0.set_xlim(6, 62.5)
    ax0.set_ylim(-5, 140)
    ax0.tick_params(labelsize=7.6)
    ax0.legend(loc="upper left", fontsize=6.4, frameon=True, facecolor=WHITE, edgecolor=LIGHT_GRAY,
               borderpad=0.25, labelspacing=0.22)
    ax0.grid(True, ls=":", lw=0.45, color=LIGHT_GRAY)

    # Right panel: log-scale absorption margin A vs the least F'(s) over even s (kernel certificates)
    ax1.semilogy(ks, min_av, "-o", color=TEAL, lw=1.5, ms=3.2,
                 label=r"$\min F'(s)$, even $s \in [e+u,\, 3(e+u)]$")
    ax1.semilogy(ks, A_mass, "--s", color=CRIMSON, lw=1.4, ms=2.9, label=r"Negative mass $A = \sum_{r \in \mathcal{N}} |F'(r)|$")
    ax1.fill_between(ks, A_mass, min_av, color=TEAL, alpha=0.14)
    kc = int(ks[np.argmin(min_av / A_mass)])
    ic = list(ks).index(kc)
    ax1.scatter([kc], [min_av[ic]], color=GOLD, edgecolor=DARK_NAVY, s=42, zorder=6, lw=0.9)
    ax1.annotate(f"Closest k = {kc}:\nA = {A_mass[ic]}, min F' = {min_av[ic]}", xy=(kc, min_av[ic]),
                 xytext=(19, 8),
                 fontsize=6.9, color=DARK_NAVY, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.18", fc=WHITE, ec="none", alpha=0.85),
                 arrowprops=dict(arrowstyle="->", color=DARK_NAVY, lw=0.8))
    ax1.annotate(f"k = 60:\nA = {A_mass[-1]:.3g}\nmin F' = {min_av[-1]:.3g}", xy=(60, A_mass[-1]), xytext=(38.5, 1.8e2),
                 fontsize=6.7, color=DARK_NAVY, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.16", fc=WHITE, ec="none", alpha=0.88),
                 arrowprops=dict(arrowstyle="->", color=DARK_NAVY, lw=0.8))
    ax1.set_title("B. Kernel Absorption Margin (27 Cases)", fontsize=8.3, fontweight="bold", color=NAVY, pad=4)
    ax1.set_xlabel("Even hook length k", fontsize=8.0)
    ax1.set_ylabel("Exact integer magnitude (log scale)", fontsize=8.0)
    ax1.set_xlim(6, 62.5)
    ax1.set_ylim(2, 6e7)
    ax1.tick_params(labelsize=7.6)
    ax1.legend(loc="upper left", fontsize=6.3, frameon=True, facecolor=WHITE, edgecolor=LIGHT_GRAY,
               borderpad=0.24, labelspacing=0.20)
    ax1.grid(True, which="major", ls=":", lw=0.45, color=LIGHT_GRAY)

    fig.savefig(OUT_DIR / "failure_bands_and_certificates.png", dpi=300)
    plt.close(fig)


def make_complement_and_odd() -> None:
    """Figure 3 in Section 3 shows fixed complements and odd-k scaling,
    discussed in Section 4.
    """
    fig, (ax0, ax1) = plt.subplots(1, 2, figsize=(6.40, 2.15), dpi=300)
    fig.subplots_adjust(left=0.09, right=0.98, top=0.87, bottom=0.20, wspace=0.31)

    # Left panel: b(H, H+c) vs H for c = 2, 3, 4, 5, 6
    H_max = 22
    c_list = [2, 3, 4, 5, 6]
    b_tbl = {H: b_series(H, H + 6) for H in range(1, H_max + 1)}
    colors = {2: NAVY, 3: CRIMSON, 4: TEAL, 5: GOLD, 6: "#6B46C1"}
    markers = {2: "o", 3: "s", 4: "^", 5: "D", 6: "v"}
    for c in c_list:
        Hs = list(range(max(1, c - 1), H_max + 1))
        vals = [b_tbl[H][H + c] for H in Hs]
        lbl = f"c = {c} ({'even, slope ' + str([1,1,2,3][c//2]) + '/2' if c % 2 == 0 else 'odd, const'})"
        # Theorem 10 holds for H >= c; join each parity class of H separately there.
        for par, ls, fill in ((0, "-", colors[c]), (1, "--", WHITE)):
            Hp = [H for H in Hs[1:] if H % 2 == par]
            vp = [b_tbl[H][H + c] for H in Hp]
            ax0.plot(Hp, vp, ls, color=colors[c], lw=1.15, alpha=0.9)
            ax0.scatter(Hp, vp, s=14, marker=markers[c], facecolor=fill, edgecolor=colors[c],
                        lw=0.8, label=lbl if par == 0 else None, zorder=4)
        ax0.scatter([Hs[0]], [vals[0]], s=32, marker="x", color=colors[c], lw=1.35, zorder=5)
    ax0.text(22.4, 1.4, "filled: H even; open, dashed: H odd", ha="right", va="bottom",
             fontsize=5.8, color=DARK_NAVY)

    ax0.annotate("x marks H = c - 1 (sharpness \u00b11)", xy=(2, b_tbl[2][5]), xytext=(7.2, -3.5),
                 fontsize=6.6, color=DARK_NAVY, fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.18", fc=WHITE, ec=LIGHT_GRAY, lw=0.5, alpha=0.94),
                 arrowprops=dict(arrowstyle="->", color=DARK_NAVY, lw=0.8))
    ax0.set_title("A. Fixed-Complement Law b(H, H + c)", fontsize=8.3, fontweight="bold", color=NAVY, pad=4)
    ax0.set_xlabel("Hook length H", fontsize=8.0)
    ax0.set_ylabel("b(H, H + c)", fontsize=8.0)
    ax0.set_xlim(0.5, 22.8)
    ax0.set_ylim(-5.2, 40)
    ax0.tick_params(labelsize=7.6)
    ax0.legend(loc="upper left", fontsize=6.2, frameon=True, facecolor=WHITE, edgecolor=LIGHT_GRAY,
               borderpad=0.24, labelspacing=0.18)
    ax0.grid(True, ls=":", lw=0.45, color=LIGHT_GRAY)

    # Right panel: Normalized odd-k margins D(k, n)/q(n) vs y = 1/(K*t) for k = 3, 5, 7
    N_odd = 4600
    q_arr = q_series(N_odd)
    A_const = math.pi ** 2 / 12.0
    odd_colors = {3: NAVY, 5: TEAL, 7: GOLD}
    for k in [3, 5, 7]:
        bk = b_series(k, N_odd)
        bk1 = b_series(k + 1, N_odd)
        K = k * (k + 1)
        ys, vals = [], []
        step = 1 if k == 3 else (4 if k == 5 else 15)
        for n in range(max(20, int(0.18 * A_const * k**3 * (k + 1))), N_odd + 1, step):
            t = math.sqrt(A_const / n)
            y = 1.0 / (K * t)
            if 0.40 <= y <= 1.45:
                ys.append(y)
                vals.append((bk[n] - bk1[n]) / q_arr[n])
        ax1.plot(ys, vals, "-", color=odd_colors[k], lw=1.35, label=f"k = {k} (N* = {dict((kk, nn) for kk, _, nn in ODD_CERT)[k]})")

    y_grid = np.linspace(0.42, 1.42, 200)
    ax1.plot(y_grid, (1.0 - y_grid) / 2.0, "--", color=CRIMSON, lw=1.35, label=r"Limit $(1 - y)/2$")
    ax1.axhline(0.0, color=SLATE, lw=0.75)
    ax1.axvline(1.0, ls=":", color=SLATE, lw=0.75)
    ax1.set_title("B. Odd-k Collapse in Scaled Variable y", fontsize=8.4, fontweight="bold", color=NAVY, pad=5)
    ax1.set_xlabel(r"$y = 1 / (k(k+1)\sqrt{\pi^2 / (12n)})$", fontsize=8.0)
    ax1.set_ylabel("D(k, n) / q(n)", fontsize=8.2)
    ax1.set_xlim(0.42, 1.42)
    ax1.set_ylim(-0.26, 0.28)
    ax1.tick_params(labelsize=7.8)
    ax1.legend(loc="upper right", fontsize=6.9, frameon=True, facecolor=WHITE, edgecolor=LIGHT_GRAY)
    ax1.grid(True, ls=":", lw=0.45, color=LIGHT_GRAY)

    fig.savefig(OUT_DIR / "complement_and_odd_crossings.png", dpi=300)
    plt.close(fig)


def main() -> None:
    make_hero()
    make_architecture()
    make_bands_and_certs()
    make_complement_and_odd()
    print("Generated 4 figures in", OUT_DIR)


if __name__ == "__main__":
    main()
