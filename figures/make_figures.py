#!/usr/bin/env python3
"""
Generate publication-grade vector figures (PDF + PNG preview, Type-42 TrueType fonts,
zero Type-3 fonts) for Cycle 23 (`ARR-2026-1YEPNQ1A288J6A8S` v1).
Runs on OVH Limburgo via `/srv/venv/science/bin/python`.
"""
import itertools
import sys
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.linewidth": 0.9,
})


def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def add(a, b): return tuple(x + y for x, y in zip(a, b))
def norm2(a): return sum(x * x for x in a)


def roots_G2():
    roots = set()
    for p in itertools.permutations((1, -1, 0)): roots.add(p)
    for p in itertools.permutations((2, -1, -1)): roots.add(p)
    for p in itertools.permutations((-2, 1, 1)): roots.add(p)
    return sorted(roots)


def roots_F4():
    roots = []
    for i in range(4):
        for s in (-2, 2):
            v = [0, 0, 0, 0]; v[i] = s; roots.append(tuple(v))
    for signs in itertools.product((-1, 1), repeat=4):
        roots.append(signs)
    for i in range(4):
        for j in range(i + 1, 4):
            for si in (-2, 2):
                for sj in (-2, 2):
                    v = [0, 0, 0, 0]; v[i] = si; v[j] = sj; roots.append(tuple(v))
    return roots


def bsm_min_eig_float(R, w):
    n = R.shape[0]
    D = R.sum(axis=1)
    S_deg = (R * R.T).sum(axis=1)
    Phi = np.sum(1.0 / S_deg)
    nbrs = np.where(R[w] > 0)[0]
    non_nbrs = np.array([k for k in range(n) if k != w and R[w, k] == 0], dtype=int)
    dw = len(nbrs)
    M4 = np.zeros((dw, dw), dtype=float)
    Rw = R[w, nbrs]
    Rnn = R[np.ix_(nbrs, nbrs)]
    for a in range(dw):
        j = nbrs[a]
        M4[a, a] = 2 * Rw[a]**2 - Rw[a] * D[w] + 3 * Rw[a] * D[j] + np.sum(Rw * Rnn[:, a]) - Rw[a] * Rnn[a, a]
        for b in range(dw):
            if a != b:
                M4[a, b] = 2 * (Rw[a] * Rw[b] - Rw[a] * Rnn[a, b] - Rw[b] * Rnn[b, a])
    for k in non_nbrs:
        rk = R[nbrs, k]
        denom = float(np.dot(Rw, rk))
        if denom > 0:
            vec = -2.0 * Rw * rk
            M4 -= np.outer(vec, vec) / denom
    s_vec = Rw * R[nbrs, w]
    sm = (4.0 / S_deg[w]) * (1.0 - 1.0 / (S_deg[w] * Phi))
    M4 -= sm * np.outer(s_vec, s_vec)
    b1_inv_sqrt = 1.0 / np.sqrt(2.0 * Rw)
    M_sym = (M4 * b1_inv_sqrt[:, None]) * b1_inv_sqrt[None, :]
    M_sym = 0.5 * (M_sym + M_sym.T)
    return float(np.linalg.eigvalsh(M_sym)[0])


def lap_gap_float(R):
    L = np.diag(R.sum(axis=1)) - R
    ev = np.sort(np.linalg.eigvalsh(L))
    return float(ev[1])


def offdiag_1x1_float(R):
    n = R.shape[0]
    D = R.sum(axis=1)
    best = 1e9
    for b in range(n):
        for c in range(n):
            if b != c and R[c, b] > 0:
                tri = float(np.dot(R[c], R[:, b]) - R[c, b] * R[b, b] - R[c, c] * R[c, b])
                min_Da = min(D[a] for a in range(n) if a != b)
                val = 0.5 * (2 * min_Da + D[b] - D[c]) + tri / (2.0 * R[c, b])
                if val < best:
                    best = val
    return best


def make_R_float(roots, mode, param=1.0):
    rset = set(roots)
    n = len(roots)
    sn = min(norm2(r) for r in roots)
    R = np.zeros((n, n), dtype=float)
    for i in range(n):
        for j in range(n):
            if i == j: continue
            d = sub(roots[i], roots[j])
            if d in rset:
                if mode == "length_gamma":
                    R[i, j] = 0.5 if norm2(d) == sn else 0.5 * param
                elif mode == "chevalley_ray":
                    r = 0
                    cur = add(roots[j], roots[i])
                    while cur in rset:
                        r += 1
                        cur = add(cur, roots[i])
                    N2 = (r + 1) * (r + 1)
                    R[i, j] = 0.5 * (1.0 + param * (N2 - 1))
                elif mode == "rg_bridge":
                    ni, nj, nd = norm2(roots[i]), norm2(roots[j]), norm2(d)
                    if ni == 8 and nj == 8: R[i, j] = 0.5
                    elif ni == 4 and nj == 4: R[i, j] = 0.5 if nd == 4 else 0.0
                    else: R[i, j] = 0.5 * param
    return R


def Q_even_Bn_min(n):
    P = 2 * n**2 - 2 * n - 1
    tr = (16 * n**4 - 30 * n**3 + 6 * n**2 + 11 * n - 4) / (4 * n * P)
    det = ((n - 1) * (24 * n**5 - 96 * n**4 + 98 * n**3 + 22 * n**2 - 67 * n + 20)) / (8 * n * (2 * n - 3) * P)
    return 0.5 * (tr - np.sqrt(tr**2 - 4 * det))


def Q_Striv_Bn_min(n):
    P = 2 * n**2 - 2 * n - 1
    a = (4 * n**4 - 6 * n**3 + 3 * n - 3) / (4 * n * P)
    b = -(4 * n**3 - 4 * n**2 - 4 * n + 3) / (4 * n * P)
    d = (4 * n**4 - 2 * n**3 - 4 * n**2 + n - 3) / (4 * n * P)
    tr = a + d
    det = a * d - b * b
    return 0.5 * (tr - np.sqrt(tr**2 - 4 * det))


def Q_S_Bn_Chev_min(n):
    den = n * (17 * n**2 - 32 * n + 14)
    tr = (4624 * n**4 - 12223 * n**3 + 10432 * n**2 - 1858 * n - 1560) / (272 * den)
    det = -(92480 * n**5 - 568412 * n**4 + 1227826 * n**3 - 1088424 * n**2 + 303874 * n + 34287) / (2720 * den)
    return 0.5 * (tr - np.sqrt(tr**2 - 4 * det))


def Cn_lam0(n, p):
    return -(n**3 * p + n * p**3 - 2 * n * p - 4 * n - 2 * p**2 + 6) / (4 * n * (n**2 + p**2 - 2))


def Q_RG_F4_min(g):
    den = (g**2 + 4) * (3 * g**2 + 4)
    tr = (108 * g**6 + 795 * g**5 + 1260 * g**4 + 5004 * g**3 + 2308 * g**2 + 5760 * g + 592) / (48 * den)
    det = g * (9 * g**6 + 3474 * g**5 + 4173 * g**4 + 23112 * g**3 + 16580 * g**2 + 27648 * g + 14208) / (192 * den)
    return 0.5 * (tr - np.sqrt(tr**2 - 4 * det))


def make_fig1(out_dir: Path):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.45), gridspec_kw={"width_ratios": [1.12, 1.0]})

    # --- Panel (a): All-n B_n & C_n closure + Chevalley linear divergence ---
    ns_B = np.arange(3, 9)
    ns_C = np.arange(2, 9)
    ax1.axhspan(-6.2, 0.0, color="#fdecec", alpha=0.55, zorder=0)
    ax1.axhline(0.0, color="#444444", lw=1.0, ls="-", zorder=1)

    # B_n unweighted long vs short vs (n-2)/2 barrier
    y_Bn_long = [Q_even_Bn_min(n) for n in ns_B]
    y_Bn_short = [Q_Striv_Bn_min(n) for n in ns_B]
    y_barrier = [(n - 2) / 2.0 for n in ns_B]
    ax1.plot(ns_B, y_Bn_short, "s--", color="#2a9d8f", ms=4.5, lw=1.4, label=r"$B_n$ short $Q_S^{\mathrm{triv}}$ ($> \frac{n-2}{2}$)")
    ax1.plot(ns_B, y_barrier, ":", color="#555555", lw=1.2, label=r"Barrier $\frac{n-2}{2}$ (all-$n$ separation)")
    ax1.plot(ns_B, y_Bn_long, "o-", color="#1d3557", ms=5.0, lw=2.0, label=r"$B_n$ unw. global $\kappa_{\mathrm{BE}}^{\mathrm{cb}}$")

    # C_n p = 1, 2, 4 (solid filled for globally certified n<=6, open markers for n=7,8 UB)
    ax1.plot(ns_C, [Cn_lam0(n, 1) for n in ns_C], "v-", color="#e76f51", ms=4.5, lw=1.5, label=r"$C_n$ unw. ($p=1$, global $\forall n$)")
    ax1.plot(ns_C[:5], [Cn_lam0(n, 2) for n in ns_C[:5]], "^-", color="#d62828", ms=4.5, lw=1.5, label=r"$C_n$ len. ($p=2$, global $n\leq 6$, UB $n\geq 7$)")
    ax1.plot(ns_C[4:], [Cn_lam0(n, 2) for n in ns_C[4:]], "^:", color="#d62828", mfc="white", ms=4.8, lw=1.3)
    ax1.plot(ns_C[:5], [Cn_lam0(n, 4) for n in ns_C[:5]], "D-", color="#8d0801", ms=4.2, lw=1.6, label=r"$C_n$ Chev. ($p=4$, global $n\leq 6$, UB $n\geq 7$)")
    ax1.plot(ns_C[4:], [Cn_lam0(n, 4) for n in ns_C[4:]], "D:", color="#8d0801", mfc="white", ms=4.5, lw=1.3)

    # B_n Chevalley (exact orbit crossover at n=4; globally certified B3..B6, UB B7..B8)
    y_Bn_chev = [-0.614477] + [Q_S_Bn_Chev_min(n) for n in range(4, 9)]
    n_sw = np.linspace(4.0, 8.0, 50)
    ax1.fill_between(n_sw, -n_sw + 2.5, -n_sw + 3.0, color="#9b2226", alpha=0.18, zorder=1, label=r"Exact sandwich $(-n+\frac{5}{2},\,-n+3)$")
    ax1.plot(ns_B[:4], y_Bn_chev[:4], "P-", color="#9b2226", ms=5.8, lw=2.1, label=r"$B_n^{\mathrm{Chev}}$ (global $n\leq 6$, UB $n\geq 7$)")
    ax1.plot(ns_B[3:], y_Bn_chev[3:], "P:", color="#9b2226", mfc="white", ms=6.0, lw=1.7)

    ax1.annotate(
        "Orbit crossover\n(L $\\to$ S at $n=4$)",
        xy=(4, -1.438), xytext=(5.35, -2.35),
        fontsize=7.6, color="#7f1d1d", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#7f1d1d", lw=1.0),
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#9b2226", alpha=0.92),
    )
    ax1.set_xlim(1.8, 8.25)
    ax1.set_ylim(-6.15, 3.85)
    ax1.set_xticks(range(2, 9))
    ax1.set_xlabel(r"Rank $n$")
    ax1.set_ylabel(r"Curvature $\kappa_{\mathrm{BE}}^{\mathrm{cb}}$ / exact UB")
    ax1.set_title(r"(a) All-$n$ Closure ($B_n, C_n$) & Chevalley Linear Collapse", pad=7, fontweight="bold")
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="lower left", ncol=1, framealpha=0.95, borderpad=0.30, handlelength=1.5, fontsize=6.4)

    # --- Panel (b): Grouped bar chart of the Chevalley Sign Dichotomy ---
    labels = [r"$D_4$" + "\n(s.-laced)", r"$G_2$", r"$F_4$", r"$C_3$", r"$B_3$", r"$B_4$"]
    unw = [19 / 24, 0.218026, 1.183274, -1 / 6, 0.473139, 0.980294]
    leng = [19 / 24, 0.269460, 1.914457, -13 / 33, 0.755424, 1.720276]
    chev = [19 / 24, -3.749426, -0.999265, -119 / 138, -0.614477, -1.438299]

    x_pos = np.arange(len(labels))
    w = 0.255
    ax2.axhspan(-4.35, 0.0, color="#fdecec", alpha=0.55, zorder=0)
    ax2.axhline(0.0, color="#444444", lw=1.0, zorder=1)
    ax2.axvline(0.5, color="#666666", lw=1.0, ls="--", zorder=1)

    b1 = ax2.bar(x_pos - w, unw, width=w, color="#457b9d", edgecolor="#1d3557", lw=0.7, label="Unweighted ($r=1/2$)", zorder=3)
    b2 = ax2.bar(x_pos, leng, width=w, color="#2a9d8f", edgecolor="#1b4332", lw=0.7, label=r"Root-length ($\|\alpha-\beta\|^2 / 2\|\alpha_S\|^2$)", zorder=3)
    b3 = ax2.bar(x_pos + w, chev, width=w, color="#c1121f", edgecolor="#660708", lw=0.7, label=r"Chevalley ($\frac{1}{2} N_{\alpha,-\beta}^2$)", zorder=3)

    # Value callouts on key bars (well-separated)
    ax2.text(0, 1.00, r"$\frac{19}{24}$" + "\n(invariant)", ha="center", va="bottom", fontsize=7.5, color="#1d3557", fontweight="bold")
    ax2.text(1 + w, -3.86, r"$-3.75$", ha="center", va="top", fontsize=7.5, color="#8d0801", fontweight="bold")
    ax2.text(2, 1.99, r"$+1.91$", ha="center", va="bottom", fontsize=7.5, color="#1b4332", fontweight="bold")
    ax2.text(2 + w, -1.10, r"$-1.00$", ha="center", va="top", fontsize=7.5, color="#8d0801", fontweight="bold")
    ax2.text(5, 1.79, r"$+1.72$", ha="center", va="bottom", fontsize=7.5, color="#1b4332", fontweight="bold")
    ax2.text(5 + w, -1.53, r"$-1.44$", ha="center", va="top", fontsize=7.5, color="#8d0801", fontweight="bold")

    ax2.text(3.3, -3.55, "All 4 non-simply-laced\nfamilies flip $< 0$ under\nChevalley weights",
             ha="center", va="center", fontsize=8.0, color="#7f1d1d", fontweight="bold",
             bbox=dict(boxstyle="round,pad=0.3", fc="white", ec="#c1121f", alpha=0.94))

    ax2.set_xticks(x_pos)
    ax2.set_xticklabels(labels)
    ax2.set_ylim(-4.35, 3.65)
    ax2.set_ylabel(r"Exact global $\kappa_{\mathrm{BE}}^{\mathrm{cb}}$")
    ax2.set_title(r"(b) The Cartan–Killing Chevalley Sign Dichotomy", pad=7, fontweight="bold")
    ax2.grid(True, axis="y", ls=":", alpha=0.45)
    ax2.legend(loc="upper right", framealpha=0.95, fontsize=7.3)

    fig.tight_layout(w_pad=1.8)
    for ext in ("pdf", "png"):
        fig.savefig(out_dir / f"fig1_chevalley_sign_dichotomy_and_closure.{ext}", dpi=220, bbox_inches="tight")
    plt.close(fig)


def make_fig2(out_dir: Path):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.45), gridspec_kw={"width_ratios": [1.0, 1.08]})

    rG2 = roots_G2()
    rF4 = roots_F4()
    wL2 = next(i for i, r in enumerate(rG2) if norm2(r) == 6)
    wS2 = next(i for i, r in enumerate(rG2) if norm2(r) == 2)
    wL4 = next(i for i, r in enumerate(rF4) if norm2(r) == 8)
    wS4 = next(i for i, r in enumerate(rF4) if norm2(r) == 4)

    # --- Panel (a): Exact Linear Chevalley Ray t in [0, 1] for F4 and G2 ---
    ts = np.linspace(0.0, 1.0, 101)
    k_F4_c, k_G2_c = [], []
    for tv in ts:
        R4 = make_R_float(rF4, "chevalley_ray", tv)
        k_F4_c.append(min(bsm_min_eig_float(R4, wL4), bsm_min_eig_float(R4, wS4), offdiag_1x1_float(R4)))
        R2 = make_R_float(rG2, "chevalley_ray", tv)
        k_G2_c.append(min(bsm_min_eig_float(R2, wL2), bsm_min_eig_float(R2, wS2), offdiag_1x1_float(R2)))

    ax1.axhspan(-4.15, 0.0, color="#fdecec", alpha=0.55, zorder=0)
    ax1.axhline(0.0, color="#444444", lw=1.0, zorder=1)
    ax1.plot(ts, k_F4_c, "-", color="#1d3557", lw=2.2, label=r"$F_4$ Chevalley ray ($N^2 \in \{1, 4\}$)")
    ax1.plot(ts, k_G2_c, "--", color="#d62828", lw=2.0, label=r"$G_2$ Chevalley ray ($N^2 \in \{1, 4, 9\}$)")

    tc_G2 = 0.08517171
    tc_F4 = 0.58420556
    ax1.scatter([0.0, 0.0], [1.183274, 0.218026], color=["#1d3557", "#d62828"], s=36, zorder=5)
    ax1.scatter([tc_G2, tc_F4], [0.0, 0.0], marker="D", color=["#d62828", "#1d3557"], s=44, zorder=6)
    ax1.scatter([1.0, 1.0], [-0.999265, -3.749426], marker="s", color=["#1d3557", "#d62828"], s=42, zorder=6)

    ax1.annotate(
        r"$t_c(G_2) \approx 0.0852$",
        xy=(tc_G2, 0.0), xytext=(0.14, -1.35),
        fontsize=7.8, color="#9b2226", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#9b2226", lw=1.0),
        bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="#d62828", alpha=0.94),
    )
    ax1.annotate(
        r"$t_c(F_4) \approx 0.5842$" + "\n" + r"($\lambda_c \approx 2.753$)",
        xy=(tc_F4, 0.0), xytext=(0.56, 0.72),
        fontsize=7.8, color="#1d3557", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#1d3557", lw=1.0),
        bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="#1d3557", alpha=0.94),
    )
    ax1.annotate(
        r"$F_4^{\mathrm{Chev}}$ ($t=1$): $-0.9993$",
        xy=(1.0, -0.999265), xytext=(0.54, -1.95),
        fontsize=7.4, color="#1d3557", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#1d3557", lw=1.0),
        bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="#1d3557", alpha=0.92),
    )
    ax1.annotate(
        r"$G_2^{\mathrm{Chev}}$ ($t=1$): $-3.7494$",
        xy=(1.0, -3.749426), xytext=(0.48, -3.00),
        fontsize=7.4, color="#9b2226", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#9b2226", lw=1.0),
        bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="#d62828", alpha=0.92),
    )

    ax1.set_xlim(-0.03, 1.04)
    ax1.set_ylim(-4.10, 1.65)
    ax1.set_xlabel(r"Chevalley ray $t \in [0, 1]$ ($r_{\alpha\beta}(t) = \frac{1}{2}[1 + t(N_{\alpha,-\beta}^2 - 1)]$)")
    ax1.set_ylabel(r"Complete Bakry–Émery curvature $\kappa_{\mathrm{BE}}^{\mathrm{cb}}$")
    ax1.set_title(r"(a) Exact Linear Chevalley Ray Thresholds ($F_4$ & $G_2$)", pad=7, fontweight="bold")
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="lower left", framealpha=0.94, fontsize=7.5)

    # --- Panel (b): Self-Dual W(F_4) RG Bridge Efficiency k / gap ---
    gs = np.linspace(0.08, 6.2, 160)
    eff_rg = []
    for gv in gs:
        kv = Q_RG_F4_min(gv)
        gapv = min(6.0 * gv, 2.0 + (3.0 - 1.5 * np.sqrt(2.0)) * gv)
        eff_rg.append(kv / gapv)

    gammas = np.linspace(0.25, 6.2, 60)
    eff_len = []
    for gv in gammas:
        R4 = make_R_float(rF4, "length_gamma", gv)
        kv = min(bsm_min_eig_float(R4, wL4), bsm_min_eig_float(R4, wS4), offdiag_1x1_float(R4))
        eff_len.append(kv / lap_gap_float(R4))

    ax2.plot(gs, eff_rg, "-", color="#1d3557", lw=2.3, label=r"Self-dual $G_{\mathrm{RG}}(F_4; g)$ ($w_{SS90}=0$, $\operatorname{Aut}(F_4)$)")
    ax2.plot(gammas, eff_len, "--", color="#2a9d8f", lw=1.8, label=r"$F_4$ root-length family $\mathcal{L}_{F_4}^{\mathrm{len}}(\gamma)$")
    ax2.axhline(19 / 48, color="#e76f51", ls="-.", lw=1.4, label=r"Pure $D_4$ ($24$ roots): $\kappa/\lambda_{\mathrm{gap}} = \frac{19}{48} \approx 0.396$")
    ax2.axhline(1.183274 / 3.901924, color="#777777", ls=":", lw=1.4, label=r"Unweighted $F_4$ ($48$ roots): $\kappa/\lambda_{\mathrm{gap}} \approx 0.303$")

    # Mark kink g_gap, certified g=1,2,2.7,3, and interior peak g* = 2.703
    g_kink = 2.0 / (3.0 + 1.5 * np.sqrt(2.0))
    ax2.axvspan(0.05, g_kink, color="#eceff4", alpha=0.75, zorder=0)
    g_opt = 2.70267
    eff_opt = Q_RG_F4_min(g_opt) / (2.0 + (3.0 - 1.5 * np.sqrt(2.0)) * g_opt)
    ax2.scatter([g_opt], [eff_opt], marker="*", color="#c1121f", s=115, zorder=7)
    ax2.scatter([1.0, 2.0, 2.7, 3.0],
                [1.724848 / 2.878680, 2.539747 / 3.757359, 3.001149 / 4.372435, 3.175763 / 4.636039],
                color="#1d3557", s=34, zorder=6)
    ax2.axvline(g_kink, color="#666666", ls=":", lw=1.0)
    ax2.text(g_kink + 0.08, 0.805, r"$g_{\mathrm{gap}} \approx 0.39$" + "\n" + r"(bottleneck $\to$ dipole)", fontsize=7.2, color="#444444", va="top")

    ax2.annotate(
        r"Dipole-regime peak $g^* \approx 2.703$" + "\n" + r"$\kappa/\lambda_{\mathrm{gap}} \approx 0.686$ ($+126\%$ vs $F_4$)",
        xy=(g_opt, eff_opt), xytext=(2.85, 0.745),
        fontsize=7.5, color="#9b2226", fontweight="bold",
        arrowprops=dict(arrowstyle="->", color="#9b2226", lw=1.0),
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#c1121f", alpha=0.94),
    )
    gamma_kink = (11.0 + np.sqrt(157.0)) / 12.0
    ax2.annotate(
        r"Gap-freeze kink" + "\n" + r"($\gamma_{\mathrm{kink}} \approx 1.961$, $\lambda_{\mathrm{gap}} \equiv 6$)",
        xy=(gamma_kink, 0.3147), xytext=(0.62, 0.16),
        fontsize=7.3, color="#1b4332",
        arrowprops=dict(arrowstyle="->", color="#2a9d8f", lw=1.0),
        bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="#2a9d8f", alpha=0.94),
    )

    ax2.set_xlim(0.05, 6.2)
    ax2.set_ylim(0.10, 0.86)
    ax2.set_xlabel(r"Coupling parameter ($g$ for $G_{\mathrm{RG}}$; $\gamma$ for $\mathcal{L}_{F_4}^{\mathrm{len}}$)")
    ax2.set_ylabel(r"Curvature-to-gap efficiency $\kappa_{\mathrm{BE}}^{\mathrm{cb}} / \lambda_{\mathrm{gap}}$")
    ax2.set_title(r"(b) Self-Dual $W(F_4)$ RG-Bridge Efficiency vs. $D_4$ and $F_4$", pad=7, fontweight="bold")
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="lower right", framealpha=0.94, fontsize=7.2)

    fig.tight_layout(w_pad=1.8)
    for ext in ("pdf", "png"):
        fig.savefig(out_dir / f"fig2_f4_g2_phase_diagrams_and_rg_bridge.{ext}", dpi=220, bbox_inches="tight")
    plt.close(fig)


def main():
    out_dir = Path(__file__).resolve().parent
    make_fig1(out_dir)
    make_fig2(out_dir)
    print("FIGURES_GENERATED_OK")


if __name__ == "__main__":
    main()
