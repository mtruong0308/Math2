#!/usr/bin/env python3
"""Figure: Phase I initial configuration of the Oppenheimer-Snyder collapse.

Left panel: comoving cross-section of the star at eta = 0 (maximum expansion),
R0 = 4M = 2 r_s, with the reference circle r = 2M.  Right panel: initial data
card and the position of Phase I on the clock line eta in [0, pi].
Outputs: results/bh_collapse_figures/phase1_initial_star.{pdf,png}
"""
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
from matplotlib.patches import Circle, FancyBboxPatch
from matplotlib.gridspec import GridSpec

NAVY  = "#1B2A49"
TEAL  = "#0F766E"
AMBER = "#B45309"
SLATE = "#4B5563"
SOFTB = "#EEF3F9"
SOFTT = "#ECF7F5"
SOFTA = "#FDF6E7"
RULE  = "#CBD5E1"

STAR_CMAP = LinearSegmentedColormap.from_list(
    "star", ["#FFFDE7", "#FEF08A", "#FBBF24", "#F97316", "#B45309", "#7C2D12"])

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "results", "bh_collapse_figures")
os.makedirs(OUT, exist_ok=True)

fig = plt.figure(figsize=(7.9, 4.45), dpi=200)
gs = GridSpec(2, 2, width_ratios=[1.10, 1.0], height_ratios=[1.0, 0.21],
              left=0.025, right=0.985, bottom=0.04, top=0.93, wspace=0.10, hspace=0.18)
axA = fig.add_subplot(gs[:, 0])
axB = fig.add_subplot(gs[0, 1])
axC = fig.add_subplot(gs[1, 1])

# ---------------- Panel A: comoving cross-section at eta = 0 -----------------
axA.set_xlim(-5.4, 5.4); axA.set_ylim(-5.2, 5.2)
axA.set_aspect("equal"); axA.axis("off")
# exterior background disc
axA.add_patch(Circle((0, 0), 5.4, facecolor=SOFTB, edgecolor="none", zorder=0))
# star disc with radial gradient
N = 420
xg = np.linspace(-4.0, 4.0, N)
X, Y = np.meshgrid(xg, xg)
RHO = np.sqrt(X*X + Y*Y)
t = np.clip(RHO / 4.0, 0.0, 1.0)
rgba = STAR_CMAP(t)
rgba[..., 3] = np.clip((4.0 - RHO) / 0.05, 0.0, 1.0)
axA.imshow(rgba, extent=(-4.0, 4.0, -4.0, 4.0), origin="lower", zorder=2, aspect="equal")
axA.add_patch(Circle((0, 0), 4.0, fill=False, edgecolor=AMBER, lw=2.0, zorder=4))
# reference circle r = 2M
axA.add_patch(Circle((0, 0), 2.0, fill=False, edgecolor=NAVY, lw=1.25,
                     ls=(0, (4.5, 2.6)), zorder=5))
# centre
axA.plot([0], [0], "o", color=SLATE, ms=4.5, zorder=6)
# radial arrow R0
axA.annotate("", xy=(4.0, 0), xytext=(0.0, 0),
             arrowprops=dict(arrowstyle="<->", color=NAVY, lw=1.3), zorder=6)
axA.text(2.05, 0.28, r"$R_0=4M=2r_s$", fontsize=9.2, color=NAVY, ha="center",
         bbox=dict(facecolor="white", alpha=0.80, edgecolor="none", pad=1.2), zorder=7)
# labels
axA.text(0.0, 4.72, "exterior: Schwarzschild (mass $M$)", fontsize=8.6, color=SLATE,
         ha="center", va="center", zorder=7)
axA.text(0.0, -2.78, "interior: closed FLRW\ndust ball, at rest", fontsize=8.4,
         color="#7C2D12", ha="center", va="center", zorder=7, linespacing=1.15,
         bbox=dict(facecolor="white", alpha=0.82, edgecolor="none", pad=1.2))
axA.annotate("surface\n$\\chi=\\chi_0=\\pi/4$", xy=(4*np.cos(np.deg2rad(43)),
             4*np.sin(np.deg2rad(43))), xytext=(4.32, 3.52), fontsize=8.4, color=AMBER,
             ha="center", va="center", zorder=8, linespacing=1.15,
             bbox=dict(facecolor="white", alpha=0.82, edgecolor="none", pad=1.2),
             arrowprops=dict(arrowstyle="->", color=AMBER, lw=1.1))
axA.annotate("$r=2M$", xy=(-2.0*np.cos(np.deg2rad(18)), 2.0*np.sin(np.deg2rad(18))),
             xytext=(-3.65, 1.15), fontsize=8.4, color=NAVY, ha="center", va="center", zorder=8,
             bbox=dict(facecolor="white", alpha=0.82, edgecolor="none", pad=1.2),
             arrowprops=dict(arrowstyle="->", color=NAVY, lw=1.0))
axA.text(-0.18, -0.30, r"centre $\chi=0$", fontsize=7.8, color=SLATE, ha="center", va="top", zorder=7)
axA.set_title("(a) comoving slice at $\\eta=0$ (maximum expansion)", fontsize=9.2,
              color=NAVY, pad=4)

# ---------------- Panel B: initial data card --------------------------------
axB.set_xlim(0, 1); axB.set_ylim(0, 1); axB.axis("off")
card = FancyBboxPatch((0.015, 0.02), 0.97, 0.93, boxstyle="round,pad=0.012,rounding_size=0.03",
                      facecolor=SOFTA, edgecolor=AMBER, lw=0.9, zorder=1)
axB.add_patch(card)
axB.text(0.5, 0.90, "Initial data (Phase I, $\\eta=0$)", fontsize=9.4, color=NAVY,
         fontweight="bold", ha="center", va="center", zorder=3)
lines = [
    r"$\eta=0,\qquad \tau=0$",
    r"$\chi_0=\pi/4,\qquad a_m=4\sqrt{2}\,M$",
    r"$R_0=a_m\sin\chi_0=4M=2r_s$",
    r"compactness $\;2M/R_0=1/2$",
    r"$E=\sqrt{1-2M/R_0}=1/\sqrt{2}$",
    r"$dR/d\tau\,|_{\eta=0}=0$  (star momentarily at rest)",
    r"$v(0)=0,\quad u_{\rm ret}(0)=0,\quad 1+z=\sqrt{2}$",
]
y0 = 0.775
for k, s in enumerate(lines):
    axB.text(0.07, y0 - k*0.106, s, fontsize=8.5, color=NAVY, ha="left", va="center", zorder=3)
axB.text(0.5, 0.055, r"exterior Schwarzschild matched at $\chi=\chi_0$",
         fontsize=7.6, color=SLATE, ha="center", va="center", zorder=3)

# ---------------- Panel C: position of Phase I on the clock line -----------
axC.set_xlim(-0.65, 3.45); axC.set_ylim(-0.5, 0.9); axC.axis("off")
axC.annotate("", xy=(3.30, 0.20), xytext=(-0.10, 0.20),
             arrowprops=dict(arrowstyle="-|>", color=SLATE, lw=1.0))
for x, lab in [(0.0, "0"), (np.pi/4, r"$\pi/4$"), (np.pi/2, r"$\pi/2$"), (np.pi, r"$\pi$")]:
    axC.plot([x], [0.20], "o", color=NAVY, ms=3.6, zorder=4)
    axC.text(x, -0.05, lab, fontsize=7.8, color=NAVY, ha="center", va="top")
axC.plot([0], [0.20], "o", color=AMBER, ms=7.0, zorder=5, mec="white", mew=0.8)
axC.text(0.0, 0.55, "Phase I (here)", fontsize=7.9, color=AMBER, ha="center", va="bottom")
axC.text(np.pi/4, 0.52, "II", fontsize=7.3, color=SLATE, ha="center", va="bottom")
axC.text(np.pi/2, 0.52, "III", fontsize=7.3, color=SLATE, ha="center", va="bottom")
axC.text(0.78*np.pi, 0.52, "IV", fontsize=7.3, color=SLATE, ha="center", va="bottom")
axC.text(2.55, -0.36, r"clock $\eta$", fontsize=7.8, color=SLATE, ha="center", va="center")

fig.savefig(os.path.join(OUT, "phase1_initial_star.pdf"))
fig.savefig(os.path.join(OUT, "phase1_initial_star.png"), dpi=160)
print("wrote", os.path.join(OUT, "phase1_initial_star.pdf"), "and .png")
