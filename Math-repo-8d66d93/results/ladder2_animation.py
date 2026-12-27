"""The near-null ladder and the fixed-C truncation at r = sqrt2 and r = phi, side by side.

Along a unit orbit xi_k = q_k(p_k - r q_k) increases geometrically to L_O = m_O/(r-r'),
while the rapidity grows by Delta = log(eps) per step.  Since xi increases to L_O, the
ladder S_C = {q(p-rq) <= C} keeps an orbit completely iff L_O <= C, and only finitely many
of its points otherwise.  So the fixed-C limit is (1/Delta) sum_{L_O <= C} w_O, and at C = 1:

   r = sqrt2:  keeps the orbits of invariants 1, 2  ->  1 + 1/8 = 1.125
               of the total zeta(6)*1.1323888 = 1.1520278   ->  2.35% lost
   r = phi:    keeps the Fibonacci orbit only       ->  1
               of the total zeta(3)L(3,chi_5) = 1.0275480  ->  2.68% lost

Writes ladder2.gif, ladder2.mp4, ladder2_preview.png next to this file.
"""
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FuncFormatter
from PIL import Image

HERE = os.path.dirname(os.path.abspath(__file__))
PHI = (1 + 5 ** 0.5) / 2
SQ2 = 5 ** 0.5 / (5 ** 0.5)  # placeholder, replaced below
SQ2 = np.sqrt(2.0)
Z6 = np.pi ** 6 / 945
ETA_MAX, T0, T1, C1, CMAX = 34.0, 1.2, 34.0, 1.0, 45.0
NPH1, NPH2 = 80, 52
NMAX = 130


def build(kind):
    if kind == "sqrt2":
        r, eps, delta = SQ2, 3 + 2 * SQ2, np.log(3 + 2 * SQ2)
        arep = lambda N: N / (2 * SQ2)
        reps = [(p, q) for q in range(1, 2 * int(np.sqrt(NMAX)) + 2)
                for p in range(int(np.ceil(1.5 * q)), int(np.floor(np.sqrt(2 * q * q + NMAX))) + 1)
                if 1 <= p * p - 2 * q * q <= NMAX]
        step = lambda P, Q: (3 * P + 4 * Q, 2 * P + 3 * Q)
        def eta_xi(P, Q, N):
            return 0.5 * np.log((P + SQ2 * Q) ** 2 / N), Q * N / (P + SQ2 * Q)
        a_eta = 1.3070823294767663
        label = r"$r=\sqrt{2}$"
    else:
        r, eps, delta = PHI, PHI ** 2, np.log(PHI ** 2)
        arep = lambda N: N / np.sqrt(5)
        reps = [(p, q) for q in range(1, int(np.sqrt(NMAX)) + 2)
                for p in range(2 * q, int((q + np.sqrt(5 * q * q + 4 * NMAX)) / 2) + 1)
                if 1 <= p * p - p * q - q * q <= NMAX]
        step = lambda P, Q: (2 * P + Q, P + Q)
        def eta_xi(P, Q, N):
            return 0.5 * np.log((P + PHI * Q) * (P + Q / PHI) / N), Q * N / (P + Q / PHI)
        a_eta = 0.7044788044263496
        label = r"$r=\varphi$"
    orbs = []
    for (p, q) in reps:
        P, Q = int(p), int(q)
        pts = []
        for _ in range(200):
            N = P * P - (Q * Q if kind == "sqrt2" else 0) - (P * Q + Q * Q if kind != "sqrt2" else 0)
            N = P * P - 2 * Q * Q if kind == "sqrt2" else P * P - P * Q - Q * Q
            e, x = eta_xi(P, Q, N)
            if e > ETA_MAX:
                break
            pts.append((e, x))
            P, Q = step(P, Q)
        NN = p * p - 2 * q * q if kind == "sqrt2" else p * p - p * q - q * q
        orbs.append(dict(N=NN, L=NN / (2 * SQ2) if kind == "sqrt2" else NN / np.sqrt(5),
                         w=NN ** -3.0, pts=pts))
    orbs.sort(key=lambda o: o["L"])
    return dict(r=r, delta=delta, orbs=orbs, a_eta=a_eta, label=label,
                tot=sum(o["w"] for o in orbs))


B = {"sqrt2": build("sqrt2"), "phi": build("phi")}
for k, d in B.items():
    kept = sum(o["w"] for o in d["orbs"] if o["L"] <= C1)
    d["frac"] = kept / d["tot"]
    print(f"{k}: orbits {len(d['orbs'])}  total {d['tot']:.7f}  kept@C=1 {kept:.6f} "
          f"({d['frac']:.6f})  deficit {100*(1-d['frac']):.2f}%")

fig = plt.figure(figsize=(12.4, 8.4), dpi=104)
axL = fig.add_axes([0.055, 0.545, 0.395, 0.40])
axR = fig.add_axes([0.565, 0.545, 0.395, 0.40])
axbL = fig.add_axes([0.055, 0.075, 0.395, 0.33])
axbR = fig.add_axes([0.565, 0.075, 0.395, 0.33])

def frame(i):
    if i < NPH1:
        T = T0 + (T1 - T0) * i / (NPH1 - 1); C = C1; phase = 1
    else:
        T = T1; C = 10 ** (np.log10(C1) + (np.log10(CMAX) - np.log10(C1)) * (i - NPH1) / (NPH2 - 1)); phase = 2
    for key, axo, axb in (("sqrt2", axL, axbL), ("phi", axR, axbR)):
        d = B[key]; axo.clear(); axb.clear()
        kept = [o for o in d["orbs"] if o["L"] <= C]
        cx, cy = [], []
        for o in d["orbs"]:
            col = "C2" if o["L"] <= C else "0.74"
            xs = [e for (e, x) in o["pts"]]; ys = [np.log10(x) for (e, x) in o["pts"]]
            axo.plot(xs, ys, lw=0.8, color=col, alpha=0.85)
            if o["L"] <= C:
                for (e, x) in o["pts"]:
                    if e < T and x <= C:
                        cx.append(e); cy.append(np.log10(x))
        if cx:
            axo.plot(cx, cy, "o", ms=3.6, mfc="C2", mec="k", mew=0.4, zorder=5)
        axo.axhline(np.log10(C), color="C1", lw=2.0, zorder=6,
                    label=rf"$\xi=q(p-rq)=C$, $C={C:.2f}$")
        axo.axvline(T, color="C0", lw=2.0, zorder=6, label=rf"$\eta=T={T:.1f}$")
        axo.set_xlim(0, ETA_MAX); axo.set_ylim(-0.9, 2.45)
        axo.set_xlabel(r"rapidity $\eta$"); axo.set_ylabel(r"$\log_{10}\xi$")
        axo.set_title(f"{d['label']}:  orbits kept at $C={C:.2f}$: {len(kept)} of {len(d['orbs'])}",
                      fontsize=10.0)
        axo.legend(loc="lower right", fontsize=7.6, frameon=False)

        if phase == 1:
            Ts = np.linspace(T0, T, 150); rat = []
            for t in Ts:
                num = sum(o["w"] * sum(1 for (e, x) in o["pts"] if e < t and x <= C) for o in d["orbs"])
                den = sum(o["w"] * sum(1 for (e, x) in o["pts"] if e < t) for o in d["orbs"])
                rat.append(num / den if den > 0 else np.nan)
            axb.plot(Ts, rat, lw=1.4, color="C3")
            axb.axhline(1.0, ls="--", lw=1.0, color="k", label="no truncation")
            axb.axhline(d["frac"], ls="-.", lw=1.3, color="C0",
                        label=rf"$C=1$: {d['frac']:.5f}")
            axb.fill_between([T0, T1], d["frac"], 1.0, color="C3", alpha=0.18)
            axb.text((T0 + T1) / 2, (d["frac"] + 1) / 2,
                     f"permanently {100*(1-d['frac']):.2f}% short",
                     ha="center", va="center", fontsize=9.0, color="C3")
            axb.set_xlim(T0, T1); axb.set_ylim(d["frac"] - 0.012, 1.002)
            axb.set_xlabel(r"$T$"); axb.set_ylabel("share of the amplitude kept")
            axb.legend(loc="lower right", fontsize=7.8, frameon=False)
        else:
            Cs = np.geomspace(0.3, 60, 900); vals = []; acc = 0.0
            order = np.argsort([o["L"] for o in d["orbs"]])
            j2 = 0; Lo = [o["L"] for o in d["orbs"]]; Wo = [o["w"] for o in d["orbs"]]
            for c in Cs:
                while j2 < len(order) and Lo[order[j2]] <= c:
                    acc += Wo[order[j2]]; j2 += 1
                vals.append(max(1.0 - acc / d["tot"], 1e-7))
            axb.loglog(Cs, vals, lw=1.5, color="C3", label="deficit")
            Cg = np.geomspace(1.0, 60, 40)
            axb.loglog(Cg, vals[100] * (Cg / Cs[100]) ** -2.0, ls=":", lw=1.0, color="k",
                       label=r"$\propto C^{-2}$")
            cur = max(1.0 - sum(o["w"] for o in d["orbs"] if o["L"] <= C) / d["tot"], 1e-7)
            axb.plot([C], [cur], "o", ms=6, color="C1", zorder=5)
            axb.set_xlim(0.3, 60); axb.set_ylim(3e-5, 0.2)
            axb.xaxis.set_major_formatter(FuncFormatter(lambda v, _: f"{v:g}"))
            axb.set_xlabel(r"$C$"); axb.set_ylabel("fraction of the amplitude lost")
            axb.text(0.03, 0.94, f"$C={C:.2f}$: loss {100*cur:.3f}%\n(colours: orbits $m\\leq130$)",
                     transform=axb.transAxes, va="top", fontsize=8.6, family="monospace")
            axb.legend(loc="lower left", fontsize=7.6, frameon=False)

        axb.set_title(("phase 1: $T\\to\\infty$ at $C=1$" if phase == 1
                       else "phase 2: raising $C$"), fontsize=9.6)
    fig.canvas.draw()
    return Image.fromarray(np.asarray(fig.canvas.buffer_rgba())[:, :, :3])

frames = [frame(i) for i in range(NPH1 + NPH2)]
frames[int(NPH1 * 0.92)].save(os.path.join(HERE, "ladder2_preview.png"))
frames[0].save(os.path.join(HERE, "ladder2.gif"), save_all=True, append_images=frames[1:],
               duration=80, loop=0, optimize=True)
print("ladder2.gif written:", len(frames), "frames")
