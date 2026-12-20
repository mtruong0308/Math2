#!/usr/bin/env python3
"""Two static figures for the Kerr collapse companion paper.

kerr_geometry.{pdf,png}   : meridional Kerr-Schild section with horizon,
                            ergosphere, ring points and star surfaces R(eta),
                            plus the Kerr-data card and the phase clock.
kerr_functions.{pdf,png}  : equatorial ZAMO redshift 1/alpha(r) and frame
                            dragging omega(r)/Omega_H with the milestone
                            markers, card and clock.
"""
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec, GridSpecFromSubplotSpec
from matplotlib.patches import Circle, Ellipse, FancyBboxPatch

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "kerr_collapse_figures")
os.makedirs(OUT, exist_ok=True)

NAVY  = "#1B2A49"
TEAL  = "#0F766E"
AMBER = "#B45309"
SLATE = "#4B5563"
SOFTB = "#EEF3F9"
SOFTA = "#FDF6E7"
SOFTT = "#E3F3F0"
RULE  = "#CBD5E1"
DARK  = "#0B1220"
CRIM  = "#9F1239"

M, CHI = 1.0, 0.8
A = CHI * M
RP = M + np.sqrt(M**2 - A**2)
OMH = A / (2 * M * RP)
KAP = np.sqrt(M**2 - A**2) / (2 * M * RP)
R0 = 4.0 * M
RHO_H = np.sqrt(RP**2 + A**2)
RHO_E = np.sqrt((2 * M)**2 + A**2)
ETAH = 2.0 * np.arccos(np.sqrt(RP / R0))

FIG_W, FIG_H = 7.9, 4.45


def new_grid(left=0.025, bottom=0.04):
    fig = plt.figure(figsize=(FIG_W, FIG_H), dpi=200)
    gs = GridSpec(2, 2, width_ratios=[1.10, 1.0], height_ratios=[1.0, 0.21],
                  left=left, right=0.985, bottom=bottom, top=0.93,
                  wspace=0.10, hspace=0.18)
    return fig, gs


def bbox(alpha=0.82):
    return dict(facecolor="white", alpha=alpha, edgecolor="none", pad=1.2)


def draw_card(ax, title, lines, footer, y0=0.775, dy=0.106, fs=8.4, fsf=7.5):
    ax.set_xlim(0, 1); ax.set_ylim(0, 1); ax.axis("off")
    ax.add_patch(FancyBboxPatch((0.015, 0.02), 0.97, 0.93,
                                boxstyle="round,pad=0.012,rounding_size=0.03",
                                facecolor=SOFTA, edgecolor=AMBER, lw=0.9, zorder=1))
    ax.text(0.5, 0.90, title, fontsize=9.4, color=NAVY, fontweight="bold",
            ha="center", va="center", zorder=3)
    for k, s in enumerate(lines):
        ax.text(0.07, y0 - k * dy, s, fontsize=fs, color=NAVY,
                ha="left", va="center", zorder=3)
    ax.text(0.5, 0.055, footer, fontsize=fsf, color=SLATE, ha="center",
            va="center", zorder=3)


def draw_clock(ax, highlight=None, label=None):
    ax.set_xlim(-0.35, 3.45); ax.set_ylim(-0.85, 0.95); ax.axis("off")
    ax.annotate("", xy=(3.30, 0.0), xytext=(-0.10, 0.0),
                arrowprops=dict(arrowstyle="-|>", color=SLATE, lw=1.0))
    ticks = [(0.0, "0", -0.22), (np.pi / 2, r"$\pi/2$", -0.22),
             (ETAH, r"$\eta_h$", -0.52), (np.pi, r"$\pi$", -0.22)]
    for x, lab, y in ticks:
        ax.plot([x], [0.0], "o", color=NAVY, ms=3.4, zorder=4)
        ax.text(x, y, lab, fontsize=7.8, color=NAVY, ha="center", va="top")
    for x, lab in [(0.0, "I"), (np.pi / 4, "II"), (0.5 * (np.pi / 2 + ETAH), "III"),
                   (0.5 * (ETAH + np.pi), "IV")]:
        ax.text(x, 0.34, lab, fontsize=7.3, color=SLATE, ha="center", va="bottom")
    if highlight is not None:
        a, b = highlight
        ax.plot([a, b], [0.0, 0.0], color=AMBER, lw=3.0,
                solid_capstyle="round", zorder=5)
        for x in (a, b):
            ax.plot([x], [0.0], "o", color=AMBER, ms=5.6, mec="white", mew=0.6, zorder=6)
    if label:
        xc = 0.5 * (highlight[0] + highlight[1]) if highlight else np.pi / 2
        ax.text(xc, 0.62, label, fontsize=7.9, color=AMBER, ha="center", va="bottom")


# --------------------------------------------------------------- geometry figure
def figure_geometry():
    fig, gs = new_grid()
    axA = fig.add_subplot(gs[:, 0])
    axB = fig.add_subplot(gs[0, 1])
    axC = fig.add_subplot(gs[1, 1])

    XL = 4.85
    axA.set_xlim(-XL, XL); axA.set_ylim(-XL * 0.96, XL * 0.96)
    axA.set_aspect("equal"); axA.axis("off")
    axA.set_title("(a) meridional section: horizons and star surfaces",
                  fontsize=9.2, color=NAVY, pad=4)

    th = np.linspace(0.0, np.pi, 300)
    rE = M + np.sqrt(M**2 - A**2 * np.cos(th)**2)
    rhoE = np.sqrt(rE**2 + A**2) * np.sin(th)
    zE = rE * np.cos(th)
    rhoH = RHO_H * np.sin(th)
    zH = RP * np.cos(th)
    for sgn in (1.0, -1.0):
        axA.fill(np.concatenate([sgn * rhoE, sgn * rhoH[::-1]]),
                 np.concatenate([zE, zH[::-1]]), color=SOFTT, lw=0, zorder=1)
        axA.plot(sgn * rhoE, zE, color=TEAL, lw=1.05,
                 ls=(0, (5.0, 2.0, 1.4, 2.0)), zorder=5)
    axA.add_patch(Ellipse((0, 0), 2 * RHO_H, 2 * RP, facecolor=DARK, alpha=0.95,
                          edgecolor="none", zorder=2))
    axA.add_patch(Ellipse((0, 0), 2 * RHO_H, 2 * RP, fill=False, edgecolor=NAVY,
                          lw=1.35, ls=(0, (4.5, 2.5)), zorder=6))
    axA.plot([-A, A], [0, 0], "o", color="#7F1D1D", ms=4.6, mec="white", mew=0.6, zorder=7)

    # star surfaces at milestone values of eta
    for e, col, lab in [(0.0, AMBER, r"$\eta=0$"),
                        (np.pi / 2, "#D97706", r"$\eta=\pi/2$"),
                        (3 * np.pi / 4, CRIM, r"$\eta=3\pi/4$")]:
        R = R0 * np.cos(e / 2.0)**2
        rs = np.sqrt(R * R + A * A)
        tt = np.linspace(0, 2 * np.pi, 300)
        axA.plot(rs * np.cos(tt), R * np.sin(tt), color=col, lw=1.5,
                 alpha=0.95, zorder=4)
        axA.text(rs * np.cos(-0.62) + 0.18, R * np.sin(-0.62) - 0.05, lab,
                 fontsize=6.7, color=col, ha="left", va="center", zorder=8, bbox=bbox(0.7))
    # eta = eta_h: star surface coincides with the horizon ellipse
    axA.annotate(r"star $R(\eta_h)=r_+$", xy=(RHO_H * 0.707, -RP * 0.707),
                 xytext=(1.55, -3.85), fontsize=6.7, color=NAVY, ha="left",
                 va="center", zorder=8, bbox=bbox(),
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.9))
    axA.text(0.0, 4.30, "spin axis", fontsize=6.2, color=SLATE, ha="center",
             va="bottom", zorder=8)
    axA.plot([0, 0], [-4.4, 4.2], color=SLATE, lw=0.6, alpha=0.28, zorder=0)

    axA.annotate("horizon $r_+$", xy=(RHO_H * 0.707, RP * 0.707),
                 xytext=(2.30, 3.05), fontsize=6.8, color=NAVY, ha="left",
                 va="center", zorder=8, bbox=bbox(),
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.9))
    axA.annotate("ergosphere $r_E(\\theta)$", xy=(-rhoE[195], zE[195]),
                 xytext=(-4.65, -2.75), fontsize=6.8, color=TEAL, ha="left",
                 va="center", zorder=8, bbox=bbox(),
                 arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.9))
    axA.annotate("ring singularity $\\rho=a$", xy=(-A, 0.0),
                 xytext=(-4.65, 1.45), fontsize=6.8, color="#7F1D1D", ha="left",
                 va="center", zorder=8, bbox=bbox(),
                 arrowprops=dict(arrowstyle="->", color="#7F1D1D", lw=0.9, shrinkB=3))
    axA.text(0.0, -4.45, r"$\rho/M$", fontsize=6.4, color=SLATE, ha="center",
             va="bottom")
    axA.text(-4.75, 0.0, r"$z/M$", fontsize=6.4, color=SLATE, ha="center",
             va="center", rotation=90)

    draw_card(axB, "Kerr geometry ($M=1$, $a/M=0.8$)", [
        r"$r_\pm = M\pm\sqrt{M^2-a^2}=1.6M,\ 0.4M$",
        r"$r_E(\theta)=M+\sqrt{M^2-a^2\cos^2\theta}$",
        r"$r_E(\pi/2)=2M,\qquad r_E(0)=r_+$",
        r"$\Omega_H=a/(2Mr_+)=0.25/M$",
        r"$\kappa=\sqrt{M^2-a^2}/(2Mr_+)=0.1875/M$",
        r"$A=4\pi(r_+^2+a^2)=12.8\pi M^2$",
        r"$\rho_h=\sqrt{r_+^2+a^2}=1.789M$",
    ], "ring: $r=0$, $\\theta=\\pi/2$ is the circle $\\rho=a=0.8M$")
    draw_clock(axC, highlight=None, label=None)
    fig.savefig(os.path.join(OUT, "kerr_geometry.pdf"))
    fig.savefig(os.path.join(OUT, "kerr_geometry.png"), dpi=200)
    plt.close(fig)


# --------------------------------------------------------------- functions figure
def figure_functions():
    fig, gs = new_grid(left=0.095, bottom=0.10)
    gsL = GridSpecFromSubplotSpec(2, 1, subplot_spec=gs[:, 0],
                                  height_ratios=[2.55, 1.0], hspace=0.55)
    axR = fig.add_subplot(gsL[0, 0])
    axW = fig.add_subplot(gsL[1, 0], sharex=axR)
    axB = fig.add_subplot(gs[0, 1])
    axC = fig.add_subplot(gs[1, 1])

    def om(r):
        D = r * r - 2 * M * r + A * A
        Ae = (r * r + A * A)**2 - A * A * D
        return 2 * M * A * r / Ae

    def al(r):
        D = r * r - 2 * M * r + A * A
        Ae = (r * r + A * A)**2 - A * A * D
        return np.sqrt(np.maximum(r * r * D / Ae, 0.0))

    R = RP + np.geomspace(1e-5, 6.0 - RP, 700)
    Z = 1.0 / al(R)
    W = om(R) / OMH
    m = Z <= 1000.0

    for ax in (axR, axW):
        ax.set_xlim(1.55, 6.0)
        for s in ("top", "right"):
            ax.spines[s].set_visible(False)
        for s in ("left", "bottom"):
            ax.spines[s].set_color(RULE)
        ax.tick_params(labelsize=7.2, length=2.5, pad=1.5)
        ax.axvspan(1.55, RP, color="#E2E8F0", alpha=0.55, lw=0, zorder=0)
        ax.axvline(RP, color=NAVY, lw=1.1, ls=(0, (4.0, 2.4)), zorder=2)
        ax.axvline(2.0, color=TEAL, lw=0.95, ls=(0, (5.0, 2.0, 1.4, 2.0)), zorder=2)

    axR.set_yscale("log"); axR.set_ylim(1.0, 1000.0)
    axR.set_ylabel(r"$1/\alpha$   (ZAMO redshift, equator)", fontsize=8, labelpad=2)
    axR.set_title("(b) equatorial Kerr functions", fontsize=9.2, color=NAVY, pad=4)
    axR.tick_params(labelbottom=False)
    axR.plot(R[m], Z[m], color=NAVY, lw=1.45, zorder=4)
    axR.axhline(1.0, color=RULE, lw=0.6, zorder=0)
    for e, tx, ty in [(0.0, 4.08, 1.58), (np.pi / 4, 3.32, 1.78),
                      (np.pi / 2, 2.10, 3.35)]:
        rr = float(R0 * np.cos(e / 2.0)**2)
        zz = 1.0 / float(al(rr))
        axR.plot([rr], [zz], "o", color=AMBER, ms=4.8, mec="white", mew=0.7, zorder=8)
        axR.text(tx, ty, rf"$\eta={0 if e == 0 else ('\\pi/4' if abs(e-np.pi/4)<1e-6 else '\\pi/2')}$",
                 fontsize=7.0, color=AMBER, ha="left", va="bottom")
    axR.text(0.035, 0.95, r"$1+z=1/\alpha$", transform=axR.transAxes, va="top",
             ha="left", fontsize=7.2, color=NAVY,
             bbox=dict(facecolor="white", alpha=0.7, edgecolor="none", pad=1.0))

    axW.set_ylim(0.0, 1.06)
    axW.set_ylabel(r"$\omega/\Omega_H$", fontsize=8, labelpad=2)
    axW.set_xlabel(r"$r/M$   (equatorial Boyer–Lindquist radius)", fontsize=8, labelpad=1.5)
    axW.plot(R, W, color=TEAL, lw=1.4, zorder=4)
    for e in (0.0, np.pi / 4, np.pi / 2):
        rr = float(R0 * np.cos(e / 2.0)**2)
        ww = float(om(rr) / OMH)
        axW.plot([rr], [ww], "o", color=AMBER, ms=4.6, mec="white", mew=0.7, zorder=8)
    axW.text(0.985, 0.92, r"$\omega(r_+)=\Omega_H=0.25/M$",
             transform=axW.transAxes, ha="right", va="top", fontsize=6.7,
             color=SLATE, bbox=dict(facecolor="white", alpha=0.7, edgecolor="none", pad=0.8))

    draw_card(axB, "Equatorial Kerr functions", [
        r"$\omega=-g_{t\phi}/g_{\phi\phi}=2Mar/\mathcal{A}$",
        r"$\alpha=\sqrt{\Sigma\Delta/\mathcal{A}}$",
        r"$1+z=1/\alpha$  (ZAMO, $L=0$ photon)",
        r"$\omega(r_+)=\Omega_H=a/(2Mr_+)$",
        r"$\alpha(r_+)=0,\quad \alpha(\infty)=1$",
        r"$r=4M$: $1/\alpha=1.401,\ \omega/\Omega_H=0.094$",
        r"$r=2M$: $1/\alpha=2.872,\ \omega/\Omega_H=0.606$",
    ], "dashed: $r_+$;  dash-dot: $r_E(\\pi/2)=2M$")
    draw_clock(axC, highlight=(0.0, ETAH), label="Phase V (surface outside horizon)")
    fig.savefig(os.path.join(OUT, "kerr_functions.pdf"))
    fig.savefig(os.path.join(OUT, "kerr_functions.png"), dpi=200)
    plt.close(fig)


if __name__ == "__main__":
    figure_geometry()
    figure_functions()
    print("wrote kerr_geometry and kerr_functions")
