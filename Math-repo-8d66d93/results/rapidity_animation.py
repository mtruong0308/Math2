"""Animate the rapidity envelope at r = phi.

Top panel:  the staircase Phi_r(T) (the chamber sum over 0 < eta < T) and its envelope a_eta*T.
Bottom:     the chamber n4 > phi|n0| in the (n0,n4) plane, with the modes inside the rapidity
            window 0 < eta < T lit, coloured by log10 of their weight Q^{-3}, and the edge of
            the window n4 = phi|n0| coth T drawn.

The data are exact: delta_q from the integer numerator N^2-5q^2, no cancellation.
Writes rapidity.gif, rapidity.mp4, rapidity_preview.png next to this file.
"""
import os
from math import isqrt
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec
from matplotlib.ticker import FuncFormatter
from PIL import Image

HERE = os.path.dirname(os.path.abspath(__file__))
PHI = (1 + 5 ** 0.5) / 2
A_ETA = 0.7044788044263496          # theorem 12.1
TMAX = 8.0
NFRAMES = 96

# ---- ladder data, exact ----
Qmax = int((np.exp(2 * TMAX) - 1) / (2 * PHI)) + 10
q = np.arange(1, Qmax + 1, dtype=np.int64)
m5 = np.floor(q * 5 ** 0.5).astype(np.int64)                                      # floor(q sqrt5)
qq5 = 5 * q * q
m5 += (qq5 >= (m5 + 1) * (m5 + 1)).astype(np.int64)
m5 -= (qq5 < m5 * m5).astype(np.int64)
p = (q + m5) // 2 + 1                                                            # ceil(q phi)
N = 2 * p - q
num = (N * N - 5 * q * q).astype(np.float64)            # exact integer
delta = num / (2.0 * (N + q * 5 ** 0.5))
eta = 0.5 * np.log((p + PHI * q) / (p - PHI * q))
w = (delta * (2 * PHI * q + delta)) ** -3
order = np.argsort(eta)
eta_s, cum = eta[order], np.cumsum(2 * w[order])
eta_s = np.concatenate(([0.0], eta_s)); cum = np.concatenate(([0.0], cum))

# ---- display sample over the whole ladder (log-spaced in q, so eta fills 0..TMAX) ----
sidx = np.unique(np.geomspace(1, len(eta), 24000).astype(np.int64)) - 1
ge, gw = eta[sidx], w[sidx]

fig = plt.figure(figsize=(9.0, 7.2), dpi=110)
gs = GridSpec(2, 1, height_ratios=[1.0, 1.05], hspace=0.34,
              left=0.09, right=0.97, top=0.94, bottom=0.09)
ax1, ax2 = fig.add_subplot(gs[0]), fig.add_subplot(gs[1])

def frame(i):
    T = 0.3 + (TMAX - 0.3) * i / (NFRAMES - 1)
    ax1.clear(); ax2.clear()
    k = np.searchsorted(eta_s, T)
    Phi = cum[k - 1]
    tg = np.geomspace(0.3, T, 5000)
    kg = np.searchsorted(eta_s, tg)
    ax1.plot(tg, cum[kg - 1], lw=1.1, color="C0", drawstyle="steps-post")
    ax1.plot([0, TMAX], [0, A_ETA * TMAX], ls="--", lw=1.0, color="k",
             label=r"envelope $a_\eta T$,  $a_\eta=0.7044788044\ldots$")
    ax1.set_xlim(0, TMAX); ax1.set_ylim(0, 1.02 * A_ETA * TMAX)
    ax1.set_xlabel(r"rapidity $T$"); ax1.set_ylabel(r"$\Phi_\varphi(T)$")
    ax1.legend(loc="upper left", fontsize=8, frameon=False)
    ax1.set_title("the staircase of the cone-restricted sum, $r=\\varphi$", fontsize=10)
    ax1.text(0.985, 0.06, f"$T={T:.2f}$\n$\\Phi={Phi:.3f}$\n$\\Phi/T={Phi/T:.4f}$   "
             f"$a_\\eta={A_ETA:.4f}$", transform=ax1.transAxes, ha="right", va="bottom",
             fontsize=8.5, family="monospace")

    sel = ge < T
    ax2.scatter(ge[sel], gw[sel], c=np.log10(gw[sel]), s=2.6, cmap="viridis",
                vmin=-9, vmax=-0.5, linewidths=0)
    ax2.set_xscale("log"); ax2.set_yscale("log")
    ax2.set_xlim(0.95, TMAX * 1.02); ax2.set_ylim(1e-9, 3)
    ax2.set_xlabel(r"rapidity $\eta_q$ of the nearest-above mode at denominator $q$")
    ax2.set_ylabel(r"its weight $Q^{-3}$")
    ax2.set_title("the jumps that build the staircase: one per denominator", fontsize=10)
    ax2.set_xticks([1, 1.5, 2, 3, 4, 6, 8])
    ax2.xaxis.set_major_formatter(FuncFormatter(lambda v, _: f"{v:g}"))
    ax2.xaxis.set_minor_formatter(FuncFormatter(lambda v, _: ""))
    ax2.text(0.985, 0.94, f"$\\eta<T$:  {sel.sum():,} of {len(ge):,} denominators shown",
             transform=ax2.transAxes, ha="right", va="top", fontsize=8.5, family="monospace")
    fig.canvas.draw()
    return Image.fromarray(np.asarray(fig.canvas.buffer_rgba())[:, :, :3])

frames = [frame(i) for i in range(NFRAMES)]
fig.savefig(os.path.join(HERE, "rapidity_preview.png"), dpi=110)
frames[len(frames) * 3 // 4].save(os.path.join(HERE, "rapidity_preview.png"))
frames[0].save(os.path.join(HERE, "rapidity.gif"), save_all=True, append_images=frames[1:],
               duration=90, loop=0, optimize=True)
print("gif written:", len(frames), "frames")
