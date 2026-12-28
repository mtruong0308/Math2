"""Animate the near-null ladder and the fixed-C truncation at r = sqrt2.

Along a unit orbit xi_k = q_k(p_k - sqrt2 q_k) INCREASES geometrically to L_O = m_O/(2 sqrt2),
while the rapidity increases by Delta = log(3+2 sqrt2) per step.  The ladder S_C = {xi <= C}
therefore keeps an orbit completely iff L_O <= C and only finitely many of its points
otherwise.  So the fixed-C Cesaro limit is (2 zeta(6)/Delta) * sum_{L_O <= C} m_O^{-3}, which
at C = 1 keeps only the norms 1 and 2: (1 + 1/8)/1.1323887 = 0.9935, i.e. 0.65% short, and the
deficit does not decay as T -> infinity.

Phase 1 (T sweep, C = 1): the counted points accumulate and the running slope settles 0.65% low.
Phase 2 (C sweep): only C -> infinity recovers a_eta, one orbit at a time.

Writes ladder.gif, ladder.mp4, ladder_preview.png next to this file.
"""
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FuncFormatter
from PIL import Image

HERE = os.path.dirname(os.path.abspath(__file__))
SQ2 = np.sqrt(2.0)
EPS = 3 + 2 * SQ2
DELTA = np.log(EPS)
Z6 = np.pi ** 6 / 945
A_ETA = 2 * Z6 * 1.1323887529 / DELTA          # 1.3070823295
NPLOT = 220                                     # orbits shown
ETA_MAX, T0, T1 = 34.0, 1.2, 34.0
C_FIX = 1.0
NPH1, NPH2 = 84, 58

# ---- orbits ----
reps = []
for q in range(1, 2 * int(np.sqrt(NPLOT)) + 1):
    for p in range(max(int(np.ceil(SQ2 * q)), int(np.ceil(1.5 * q))), int(np.floor(np.sqrt(2 * q * q + NPLOT))) + 1):
        if np.gcd(p, q) != 1:
            continue
        N = p * p - 2 * q * q
        if 1 <= N <= NPLOT:
            reps.append((p, q, N))
orbits = []
for (p, q, N) in reps:
    P, Q = int(p), int(q)
    pts = []
    for _ in range(200):
        NN = P * P - 2 * Q * Q                     # exact positive integer
        xi = Q * NN / (P + SQ2 * Q)                # = q(p - sqrt2 q), no cancellation
        eta = np.log((P + SQ2 * Q) / np.sqrt(NN))
        if eta > ETA_MAX:
            break
        pts.append((eta, xi))
        P, Q = 3 * P + 4 * Q, 2 * P + 3 * Q
    orbits.append(dict(N=N, L=N / (2 * SQ2), w=N ** -3.0, pts=pts))
orbits.sort(key=lambda o: o["L"])
S0 = sum(o["w"] for o in orbits)
for Ctest in (1.0,):
    S = sum(o["w"] for o in orbits if o["L"] <= Ctest)
    print(f"check C={Ctest}: kept {sum(1 for o in orbits if o['L']<=Ctest)} orbits, "
          f"S={S:.7f}, fraction={S/S0:.6f}, value={2*Z6*S/DELTA:.7f}, a_eta={A_ETA:.7f}")

# cumulative staircase in L for phase 2
Ls = np.array([o["L"] for o in orbits]); ws = np.array([o["w"] for o in orbits])
kC = 2 * Z6 / DELTA

fig = plt.figure(figsize=(12.0, 7.2), dpi=108)
ax1 = fig.add_axes([0.055, 0.105, 0.40, 0.83])
ax2 = fig.add_axes([0.565, 0.13, 0.405, 0.76])

LOGX = lambda v: np.log10(max(v, 1e-4))

def frame(i):
    ax1.clear(); ax2.clear()
    if i < NPH1:
        T = T0 + (T1 - T0) * i / (NPH1 - 1); C = C_FIX; phase = 1
    else:
        T = T1; C = 10 ** (np.log10(C_FIX) + (np.log10(45.0) - np.log10(C_FIX)) * (i - NPH1) / (NPH2 - 1)); phase = 2

    kept = [o for o in orbits if o["L"] <= C]
    mass = 0.0
    for o in [x for x in orbits if x["N"] <= 62]:
        keep_o = o["L"] <= C
        col = "C2" if keep_o else "0.72"
        xs = [e for (e, x) in o["pts"]]; ys = [LOGX(x) for (e, x) in o["pts"]]
        ax1.plot(xs, ys, lw=0.8, color=col, alpha=0.85, zorder=2)
    # counted points
    cx, cy = [], []
    for o in orbits:
        if o["L"] > C: continue
        for (e, x) in o["pts"]:
            if e < T and x <= C:
                cx.append(e); cy.append(LOGX(x)); mass += o["w"]
    if cx:
        ax1.plot(cx, cy, "o", ms=4.2, mfc="C2", mec="k", mew=0.45, zorder=5,
                 label="counted: $\\xi\\leq C$ and $\\eta<T$")
    ax1.axhline(LOGX(C), color="C1", lw=2.0, zorder=6,
                label=rf"ladder cut $\xi=q(p-\sqrt{{2}}\,q)=C$,  $C={C:.2f}$")
    ax1.axvline(T, color="C0", lw=2.0, zorder=6, label=rf"rapidity window $\eta=T={T:.1f}$")
    for o in kept:
        ax1.plot([0, ETA_MAX], [LOGX(o["L"])]*2, ls=":", lw=0.7, color="C2", alpha=0.6, zorder=1)
    ax1.set_xlim(0, ETA_MAX); ax1.set_ylim(-0.85, 2.45)
    ax1.set_xlabel(r"rapidity $\eta$"); ax1.set_ylabel(r"$\log_{10}\xi$,   $\xi=q(p-\sqrt{2}\,q)$")
    ax1.legend(loc="lower right", fontsize=8.0, frameon=False)
    ax1.set_title("each unit orbit climbs to its asymptote $L_\\mathcal{O}=m_\\mathcal{O}/(2\\sqrt{2})$",
                  fontsize=10.2)
    ax1.text(0.02, 0.975, f"orbits kept: {len(kept)} of {len(orbits)}\n"
             f"(curves drawn for $m\\leq62$)\n"
             f"$\\sum m^{{-3}}$ kept $= {sum(o['w'] for o in kept):.6f}$\n"
             f"counted points: {len(cx)}", transform=ax1.transAxes, va="top",
             fontsize=8.6, family="monospace")

    if phase == 1:
        Ts = np.linspace(T0, T, 200)
        rat = []
        for t in Ts:
            num = sum(o["w"] * sum(1 for (e, x) in o["pts"] if e < t and x <= C) for o in orbits)
            den = sum(o["w"] * sum(1 for (e, x) in o["pts"] if e < t) for o in orbits)
            rat.append(num / den if den > 0 else np.nan)
        ax2.plot(Ts, rat, lw=1.4, color="C3",
                 label=r"$\dfrac{\sum_{\xi\leq C,\ \eta<T}m^{-3}}{\sum_{\eta<T}m^{-3}}$")
        frac = sum(o["w"] for o in orbits if o["L"] <= C) / S0
        ax2.axhline(1.0, ls="--", lw=1.1, color="k", label="no truncation")
        ax2.axhline(frac, ls="-.", lw=1.3, color="C0",
                    label=rf"$C=1$: ${frac:.6f}$")
        ax2.fill_between([T0, T1], frac, 1.0, color="C3", alpha=0.18)
        ax2.text((T0 + T1) / 2, (frac + 1.0) / 2, f"permanently {100*(1-frac):.2f}% short",
                 ha="center", va="center", fontsize=9.0, color="C3")
        ax2.set_xlim(T0, T1); ax2.set_ylim(frac - 0.006, 1.001)
        ax2.set_xlabel(r"$T$")
        ax2.set_ylabel("share of the amplitude that survives the cut")
        ax2.set_title("phase 1: run $T\\to\\infty$ with $C=1$ fixed", fontsize=10.2)
    else:
        Cs = np.geomspace(0.3, 60, 900)
        vals, acc, j = [], 0.0, 0
        order = np.argsort(Ls)
        for c in Cs:
            while j < len(order) and Ls[order[j]] <= c:
                acc += ws[order[j]]; j += 1
            vals.append(kC * acc)
        ax2.step(Cs, vals, where="post", lw=1.3, color="C3", label="fixed-$C$ limit")
        ax2.axhline(A_ETA, ls="--", lw=1.1, color="k", label=r"$a_\eta(\sqrt{2})$")
        ax2.plot([C], [kC * sum(o["w"] for o in orbits if o["L"] <= C)], "o", ms=6, color="C1", zorder=5)
        ax2.set_xscale("log"); ax2.set_xlim(0.3, 60)
        ax2.set_ylim(1.15, A_ETA + 0.012)
        ax2.set_xlabel(r"$C$"); ax2.set_ylabel("limit of the truncated mean")
        ax2.xaxis.set_major_formatter(FuncFormatter(lambda v, _: f"{v:g}"))
        ax2.set_title("phase 2: raising $C$ buys orbits one at a time", fontsize=10.2)
        ax2.legend(loc="lower right", fontsize=8.2, frameon=False)
        ax2.text(0.03, 0.95, f"$C={C:.2f}$\n"
                 f"{100*(kC*sum(o['w'] for o in orbits if o['L']<=C))/A_ETA:.3f}% of $a_\\eta$",
                 transform=ax2.transAxes, va="top", fontsize=8.8, family="monospace")
    if phase == 1:
        ax2.legend(loc="lower right", fontsize=8.2, frameon=False)
        ax2.text(0.03, 0.94, f"$T={T:.1f}$\n$C=1$", transform=ax2.transAxes,
                 va="top", fontsize=9.0, family="monospace")
    fig.canvas.draw()
    return Image.fromarray(np.asarray(fig.canvas.buffer_rgba())[:, :, :3])

frames = [frame(i) for i in range(NPH1 + NPH2)]
frames[int(NPH1 * 0.92)].save(os.path.join(HERE, "ladder_preview.png"))
frames[NPH1 + NPH2 - 1].save(os.path.join(HERE, "ladder_preview_end.png"))
frames[0].save(os.path.join(HERE, "ladder.gif"), save_all=True, append_images=frames[1:],
               duration=80, loop=0, optimize=True)
print("ladder.gif written:", len(frames), "frames")
