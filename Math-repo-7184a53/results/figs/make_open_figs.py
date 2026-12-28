"""Figures for results/tex/twisted-open.tex.

  twisted-chamber.pdf   the chamber, its ladders and its shells at r = sqrt2
  twisted-rungs.pdf     the rung decomposition at r = sqrt2
  twisted-periodic.pdf  the exact O(1) term at r = phi (Theorem 7.6)

Run from anywhere: paths are anchored at this file's directory.
"""
import math, os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch

plt.rcParams.update({"font.size": 9, "axes.labelsize": 9.5, "axes.titlesize": 9.5,
                     "legend.fontsize": 8, "xtick.labelsize": 8.5, "ytick.labelsize": 8.5})

HERE = os.path.dirname(os.path.abspath(__file__))
r2 = math.sqrt(2.0)
Delta2 = math.log(3 + 2 * r2)          # fundamental unit 3 + 2 sqrt2
ZETA6 = float(__import__("mpmath").zeta(6))

# ----------------------------------------------------------------------------
# Figure 1: chamber, fundamental wedge, ladders at r = sqrt2
# ----------------------------------------------------------------------------
def chamber_figure(n0max=18, n4max=26):
    M = np.array([[3, 4], [2, 3]])     # (n4, n0) -> (n4', n0')

    pts = [(q, p) for q in range(0, n0max + 1) for p in range(1, n4max + 1)
           if p > r2 * q + 1e-12]
    P0 = np.array([q for q, p in pts], float)
    P4 = np.array([p for q, p in pts], float)

    fig, ax = plt.subplots(figsize=(4.9, 4.4))
    ax.set_xlim(-0.8, n0max + 1.5)
    ax.set_ylim(0, n4max + 1.5)
    ax.set_xlabel(r"$n_0$")
    ax.set_ylabel(r"$n_4$")
    xx = np.linspace(-0.8, n0max + 1.5, 200)
    ax.fill_between(xx, 0, np.minimum(np.maximum(r2 * xx, 0), n4max + 2),
                    color="0.91", lw=0)
    xs = np.linspace(0, n0max + 1.5, 50)
    ax.plot(xs, r2 * xs, ls="--", color="0.35", lw=0.9)
    ax.fill([0, 0, (n4max + 2) / 1.5], [0, n4max + 2, n4max + 2],
            color="#f7e2b8", lw=0, zorder=0)
    ax.plot(np.linspace(0, (n4max + 2) / 1.5, 50),
            1.5 * np.linspace(0, (n4max + 2) / 1.5, 50),
            ls=":", color="#b07000", lw=1.0)
    ax.scatter(P0[P0 > 0], P4[P0 > 0], s=8, color="0.55", zorder=2)
    ax.scatter(np.zeros(n4max), np.arange(1, n4max + 1), s=8, color="0.25", zorder=2)
    # the arrow d -> M d for three reduced directions
    for d in [(2, 1), (3, 2), (4, 1)]:
        dd = np.array([d[1], d[0]], float)   # (n4, n0)
        Md = M @ dd
        ax.annotate("", xy=(Md[1], Md[0]), xytext=(d[0], d[1]),
                    arrowprops=dict(arrowstyle="->", color="#1f5fa8", lw=1.2,
                                    shrinkA=2, shrinkB=2), zorder=4)
        ax.scatter([d[0], Md[1]], [d[1], Md[0]], s=20, color="#1f5fa8", zorder=5)
    ax.text(12.0, 17.9, r"$\mathcal{C}$", fontsize=11)
    ax.text(10.2, 12.9, r"$Q_r=0$", fontsize=8.5, color="0.3")
    ax.text(2.0, 18.9, r"$0<\vartheta\leq\Delta$", fontsize=8.5, color="#8a5a00",
            bbox=dict(facecolor="#f7e2b8", edgecolor="none", pad=1.0))
    ax.text(2.0, 22.6, r"reduced directions", fontsize=8.5, color="#8a5a00",
            bbox=dict(facecolor="#f7e2b8", edgecolor="none", pad=1.0))
    ax.set_aspect("equal")
    fig.tight_layout()
    fig.savefig(os.path.join(HERE, "twisted-chamber.pdf"))
    plt.close(fig)


# ----------------------------------------------------------------------------
# Figure 2: the rung decomposition at r = sqrt2
# ----------------------------------------------------------------------------
def rung_figure(qmax=13, nmax=20):
    pts_rem = []
    rungs = []
    for q in range(1, qmax + 1):
        p = int(math.floor(q * r2)) + 1     # ceil(q r) since q r is irrational
        rungs.append((q, p))
        for j in range(1, nmax):
            if p + j > nmax:
                break
            pts_rem.append((q, p + j))
    fig, ax = plt.subplots(figsize=(5.9, 3.9))
    xx = np.linspace(0, qmax + 0.5, 100)
    ax.fill_between(xx, 0, np.minimum(r2 * xx, nmax + 1), color="0.92", lw=0)
    ax.plot(xx, r2 * xx, ls="--", color="0.35", lw=0.9)
    if pts_rem:
        ax.scatter([q for q, p in pts_rem], [p for q, p in pts_rem],
                   s=22, facecolor="white", edgecolor="0.45", lw=0.9, zorder=3,
                   label=r"remainder $(p_q+j,q)$, $j\geq1$")
    ax.scatter([q for q, p in rungs], [p for q, p in rungs], s=26, color="#c0392b",
               zorder=4, label=r"rungs $(p_q,q)$, $p_q=\lceil qr\rceil$")
    ax.scatter(np.zeros(nmax), np.arange(1, nmax + 1), s=10, color="#1f5fa8",
               zorder=4, label=r"axis $n_0=0$ (carries $A_\varepsilon$)")
    ax.set_xlim(-0.5, qmax + 0.6)
    ax.set_ylim(0, nmax + 1)
    ax.set_xlabel(r"$n_0$")
    ax.set_ylabel(r"$n_4$")
    ax.text(9.2, 8.5, r"$Q_r=0$", fontsize=8, color="0.3")
    ax.legend(fontsize=8, frameon=True, framealpha=0.95, edgecolor="none", loc="lower right")
    fig.tight_layout()
    fig.savefig(os.path.join(HERE, "twisted-rungs.pdf"))
    plt.close(fig)


# ----------------------------------------------------------------------------
# Figure 3: the exact O(1) term at r = phi (Theorem 7.6)
# ----------------------------------------------------------------------------
def phi_orbits(Mmax=200000):
    """Reduced directions and the constants of Theorem 7.6 at r = phi.

    r + r' = T = 1, rr' = N = -1, fundamental totally positive unit
    eps_r = d + c r = 1 + phi = phi^2 (d = c = 1).
    """
    T_, N_, d, c = 1, -1, 1, 1
    r = (T_ + math.sqrt(T_ * T_ - 4 * N_)) / 2
    rp = T_ - r
    eps = d + c * r                    # phi^2
    ep = d + c * rp                    # 1/phi^2
    Delta = math.log(eps)
    slope = r + ep / c
    ps, qs, ms, us, vs = [], [], [], [], []
    q = 1
    while True:
        disc = Mmax - N_ * q * q + (T_ * q) ** 2 / 4.0
        if disc < 0:
            break
        pmin = int(math.ceil(slope * q - 1e-9))
        if pmin <= r * q:
            pmin = int(math.floor(r * q)) + 1
        while pmin - r * q < ep * q / c - 1e-8:
            pmin += 1
        pmax = int(math.floor(T_ * q / 2 + math.sqrt(disc) + 1e-9))
        for p in range(pmin, pmax + 1):
            m = p * p - T_ * p * q + N_ * q * q
            if m <= 0 or m > Mmax or math.gcd(p, q) != 1:
                continue
            u = p - r * q
            if ep * q - c * u > 1e-9:      # reduced representative
                continue
            ps.append(p); qs.append(q); ms.append(m)
            us.append(u); vs.append(p - rp * q)
        q += 1
        if q > 4 * math.sqrt(Mmax) + 10:
            break
    ms = np.array(ms, float); us = np.array(us, float); vs = np.array(vs, float)
    w = ((r - rp) / (2 * r * ms)) ** 3
    alpha = 0.5 * np.log(2 * r * vs / ((r - rp) * us))
    lam = (r + rp) * us * us / (2 * r * ms)
    return dict(r=r, rp=rp, Delta=Delta, eps=eps, w=w, alpha=alpha, lam=lam)


def periodic_figure():
    O = phi_orbits()
    w, alpha, Delta = O["w"], O["alpha"], O["Delta"]
    W = float(w.sum())
    S1 = float((w * alpha).sum())
    eps = O["eps"]
    # E = sum_{O,k>=0} (W_{O,k} - w_O)  (Theorem 7.6)
    k = np.arange(0, 60)
    E = float(np.sum(w[:, None] * ((1 - O["lam"][:, None] * eps ** (-2 * k)[None, :]) ** -3 - 1)))
    a_eta = 2 * ZETA6 * W / Delta
    meanB = ZETA6 + 2 * ZETA6 * (W / 2 - S1 / Delta + E)

    def Bper(T):
        T = np.atleast_1d(T)
        frac = ((T[:, None] - alpha[None, :]) / Delta) % 1.0
        return ZETA6 + 2 * ZETA6 * (W - S1 / Delta + E - np.sum(w[None, :] * frac, axis=1))

    T0 = 5.0
    Ts = np.linspace(T0, T0 + 2.15 * Delta, 800)
    Bs = Bper(Ts)
    print("phi: n orbits", len(w), "W", W, "a_eta", a_eta, "E", E, "mean B", meanB)
    print("B over [T0,T0+2.15 Delta]: min %.10f max %.10f" % (Bs.min(), Bs.max()))
    # direct orbit sum Phi(T;1) - a_eta T at a few points, for comparison
    def Phi_direct(T):
        total = 0.0
        kmax = int((T + 20) / Delta) + 10
        for kk in range(kmax):
            eta = kk * Delta + alpha + 0.5 * np.log(1 - O["lam"] * eps ** (-2 * kk))
            Wk = w * (1 - O["lam"] * eps ** (-2 * kk)) ** (-3)
            total += np.sum(Wk * (eta < T))
        return ZETA6 + 2 * ZETA6 * total
    for T in (5.0, 5.5, 6.0):
        print("  T=%.1f: Phi-aT=%.10f   Bper=%.10f   diff=%.2e"
              % (T, Phi_direct(T) - a_eta * T, Bper(T)[0], float(Phi_direct(T) - a_eta * T - Bper(T)[0])))
    fig, ax = plt.subplots(figsize=(5.6, 2.9))
    ax.plot(Ts, Bs, color="#1f5fa8", lw=1.3, label=r"$B_\varphi^{\rm per}(T)$")
    ax.axhline(meanB, color="#c0392b", ls="--", lw=0.9,
               label=r"mean $\langle B\rangle=%.7f$" % meanB)
    ax.set_xlabel(r"$T$")
    ax.set_ylabel(r"$\Phi_{\mathcal{C}}(T;1)-a_\eta T$")
    ax.set_xlim(T0, T0 + 2.15 * Delta)
    ax.legend(fontsize=8.5, frameon=False, loc="lower right")
    ax.text(T0 + 0.04, meanB + 0.05,
            r"$\Delta=2\log\varphi=%.4f$" % Delta, fontsize=8.5, color="0.25")
    fig.tight_layout()
    fig.savefig(os.path.join(HERE, "twisted-periodic.pdf"))
    plt.close(fig)


if __name__ == "__main__":
    chamber_figure()
    rung_figure()
    periodic_figure()
    print("figures written")
