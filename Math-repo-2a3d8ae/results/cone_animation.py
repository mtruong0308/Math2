"""Animate the restricted cone n4 > k|n0| at r = phi.

Left:  the lattice in the (n0,n4) quadrant. The boundary n4 = k|n0| sweeps down towards the
       light cone n4 = phi|n0|; points it passes become modes of the cone, coloured by
       log10 Q^{-3} (bright = near-null = heavy).
Right: the cone sum S(k) against the rapidity eta_max = artanh(phi/k), a staircase with jumps
       at the rationals, and the envelope zeta(6) + a_eta * eta_max.  This is the exact sum
       (every pair in the chamber, not only the nearest-above one per denominator); the
       nearest-above ladder is lower by the constant 0.01158 at every T, which is the
       one-term collapse lemma's remainder.

Exact data: delta_q from the integer numerator N^2-5q^2.  Writes cone.gif, cone.mp4,
cone_preview.png next to this file.
"""
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec
from matplotlib.ticker import FuncFormatter
from PIL import Image

HERE = os.path.dirname(os.path.abspath(__file__))
PHI = (1 + 5 ** 0.5) / 2
A_ETA = 0.7044788044263496
Z6 = np.pi ** 6 / 945
TEND, NFRAMES = 5.0, 104

# ---------- the exact staircase: every pair in the chamber ----------
# S(k) = zeta(6) + 2 * sum over (p,q), q>=1, p>phi*q, eta(p,q)<T of (p^2-phi^2 q^2)^{-3}.
# For each q we take the JM first admissible p (eta<TEND); the omitted p-tail per q is at most
# (2 phi q)^{-3}/(2 J^2), so summed over q it is below zeta(3)(2phi)^{-3}/(2 JM^2) = 0.071/JM^2.
JM = 340
CT = 2 * PHI / (np.exp(2 * TEND) - 1)
qmax = int(1 / CT) + 2
ET, WT = [], []
cth = 1.0 / np.tanh(TEND)
for qq in range(1, qmax + 1):
    m = int(np.floor(qq * 5 ** 0.5))
    c = 5 * qq * qq
    m += 1 if c >= (m + 1) * (m + 1) else 0
    m -= 1 if c < m * m else 0
    p0 = (qq + m) // 2 + 1
    N0 = 2 * p0 - qq
    d0 = (N0 * N0 - 5 * qq * qq) / (2.0 * (N0 + qq * 5 ** 0.5))
    pmin = int(np.floor(PHI * qq * cth)) + 1          # first p with eta < TEND
    j0 = max(pmin - p0, 0)
    j = j0 + np.arange(JM)
    u = d0 + j
    v = 2 * PHI * qq + d0 + j
    ET.append(0.5 * np.log(v / u))
    WT.append((u * v) ** -3)
ET = np.concatenate(ET); WT = np.concatenate(WT)
o = np.argsort(ET)
ET, WT = ET[o], WT[o]
eta_s = np.concatenate(([0.0], ET))
cum = np.concatenate(([0.0], np.cumsum(2 * WT)))
print("pairs:", len(ET), "  2*sum w up to TEND =", cum[-1], "  tail <", 0.071 / JM ** 2)

# ladder (nearest-above only), for the check
ql = np.arange(1, int((np.exp(2 * TEND) - 1) / (2 * PHI)) + 2, dtype=np.int64)
ml = np.floor(ql * 5 ** 0.5).astype(np.int64); cl = 5 * ql * ql
ml += (cl >= (ml + 1) * (ml + 1)).astype(np.int64); ml -= (cl < ml * ml).astype(np.int64)
pl = (ql + ml) // 2 + 1; Nl = 2 * pl - ql
dl = (Nl * Nl - 5 * ql * ql).astype(float) / (2.0 * (Nl + ql * 5 ** 0.5))
el = 0.5 * np.log((pl + PHI * ql) / (pl - PHI * ql))
wl = (dl * (2 * PHI * ql + dl)) ** -3
ol = np.argsort(el); els = np.concatenate(([0.0], el[ol])); cums = np.concatenate(([0.0], np.cumsum(2 * wl[ol])))
for Tt in (2.5, 3.0, 3.592, 4.5):
    a = np.pi ** 6 / 945 + cums[np.searchsorted(els, Tt) - 1]
    b = np.pi ** 6 / 945 + cum[np.searchsorted(eta_s, Tt) - 1]
    print(f"  T={Tt}: ladder S={a:.5f}   exact S={b:.5f}   diff={b-a:+.5f}")

# ---------- lattice window ----------
N0, N4 = 30, 68
n0 = np.arange(0, N0 + 1, dtype=np.int64)
g0 = np.repeat(n0, N4)
g4 = np.tile(np.arange(1, N4 + 1, dtype=np.int64), N0 + 1).astype(float)
g0 = g0.astype(float)
Qf = g4 ** 2 - PHI ** 2 * g0 ** 2
incone = Qf > 0
g0, g4, Qf = g0[incone], g4[incone], Qf[incone]
logw = np.log10(Qf ** -3)

fig = plt.figure(figsize=(11.6, 7.4), dpi=110)
ax1 = fig.add_axes([0.045, 0.20, 0.34, 0.72])
ax2 = fig.add_axes([0.52, 0.30, 0.45, 0.50])
ax1.set_aspect("equal", adjustable="box")

def kof(T):
    return min(4.0, PHI * np.cosh(max(T, 1e-9)) / np.sinh(max(T, 1e-9))) if T > 1e-9 else 4.0

def frame(i):
    T = TEND * i / (NFRAMES - 1)
    k = kof(T)
    kprev = kof(TEND * (i - 1) / (NFRAMES - 1)) if i > 0 else 4.0
    ax1.clear()
    inside = g4 > k * g0
    entering = inside & (g4 <= kprev * g0)
    ax1.fill_between([0, N0], [0, 0], [0, k * N0], color="0.90", zorder=0, lw=0)
    ax1.scatter(g0[~inside], g4[~inside], s=1.6, color="0.72", linewidths=0, zorder=1)
    ax1.scatter(g0[inside], g4[inside], s=2.6, c=logw[inside], cmap="inferno",
                vmin=-7.0, vmax=0.0, linewidths=0, zorder=2)
    ax1.scatter(g0[entering], g4[entering], s=15, facecolors="none", edgecolors="C2",
                linewidths=0.7, zorder=3)
    ax1.plot([0, N0], [0, PHI * N0], color="C0", lw=1.3, zorder=4,
             label=r"light cone $n_4=\varphi|n_0|$")
    ax1.plot([0, N0], [0, k * N0], color="C1", lw=2.0, zorder=5,
             label=rf"cutoff $n_4=k|n_0|$,  $k={k:.4f}$")
    ax1.plot([], [], "o", mfc="none", mec="C2", ms=6, label="entered this frame")
    ax1.plot([], [], "o", color="0.72", ms=3, label="outside the cone (grey wedge)")
    ax1.set_xlim(-0.6, N0 + 0.6); ax1.set_ylim(0, N4 + 1)
    ax1.set_xlabel(r"$|n_0|$"); ax1.set_ylabel(r"$n_4$")
    ax1.legend(loc="upper center", bbox_to_anchor=(0.5, -0.075), ncol=1, fontsize=8.2,
               frameon=False, labelspacing=0.25, handlelength=1.6)
    ax1.set_title(r"the restricted cone: $n_4>k|n_0|>0$", fontsize=10.5)
    ax1.set_title(r"the restricted cone: $n_4>k|n_0|>0$" + "\n"
                  + rf"in the window ({N0}$\times${N4}): {int(inside.sum()):,} points "
                  + r"$\cdot$ colour $\log_{10}Q^{-3}$, bright = near-null", fontsize=9.4)

    ax2.clear()
    j = max(2, np.searchsorted(eta_s, T))
    xs = np.concatenate((eta_s[:j], [T]))
    ys = np.concatenate((Z6 + cum[:j], [Z6 + cum[j - 1]]))
    ax2.plot(xs, ys, lw=1.1, color="C3", drawstyle="steps-post", label=r"$S(k)$")
    tt = np.linspace(0, TEND, 400)
    ax2.plot(tt, Z6 + A_ETA * tt, ls="--", lw=1.0, color="k",
             label=r"$\zeta(6)+a_\eta\,\eta_{\max}$")
    ax2.set_xlim(0, TEND); ax2.set_ylim(0.8, Z6 + A_ETA * TEND + 1.0)
    ax2.set_xlabel(r"$\eta_{\max}=\operatorname{artanh}(\varphi/k)$")
    ax2.set_ylabel(r"$S(k)$")
    ax2.legend(loc="lower right", fontsize=8.5, frameon=False)
    ax2.set_title("the same sweep, as a staircase in the rapidity", fontsize=10.5)
    ax2.set_ylim(0.8, max(0.8 + 0.1, Z6 + A_ETA * TEND + 1.0))
    S = Z6 + cum[j - 1]
    ax2.plot([T], [S], "o", ms=5, color="C3", zorder=6)
    ax2.text(0.035, 0.93, f"$\\eta_{{\\max}}={T:.3f}$\n$S(k)={S:.4f}$\n"
             f"$S-a_\\eta\\eta_{{\\max}}-\\zeta(6)={S - Z6 - A_ETA*T:+.3f}$",
             transform=ax2.transAxes, ha="left", va="top", fontsize=9, family="monospace")
    fig.canvas.draw()
    return Image.fromarray(np.asarray(fig.canvas.buffer_rgba())[:, :, :3])

frames = [frame(i) for i in range(NFRAMES)]
frames[int(NFRAMES * 0.72)].save(os.path.join(HERE, "cone_preview.png"))
frames[6].save(os.path.join(HERE, "cone_preview_start.png"))
frames[0].save(os.path.join(HERE, "cone.gif"), save_all=True, append_images=frames[1:],
               duration=85, loop=0, optimize=True)
print("cone.gif written:", len(frames), "frames")
