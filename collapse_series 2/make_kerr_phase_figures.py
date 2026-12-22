#!/usr/bin/env python3
"""Phase I-VI figures for the Kerr collapse companion paper.

Same visual language as the Schwarzschild phase figures: left physical panel,
right phase-data card and the clock line eta in [0, pi] with the current
phase highlighted.
Outputs results/kerr_collapse_figures/kerr_phase{1..6}_*.{pdf,png}.
"""
import os
import sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec, GridSpecFromSubplotSpec
from matplotlib.patches import Circle, Ellipse, FancyBboxPatch

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import kerr_collapse_animation as anim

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
RP = 1.6
OMH = 0.25
KAP = 0.1875
R0 = 4.0
RHO_H = np.sqrt(RP**2 + A**2)
RHO_E = np.sqrt(4.0 * M**2 + A**2)
ETAH = 2.0 * np.arccos(np.sqrt(RP / R0))

STAR_CMAP = anim.STAR_CMAP

FIG_W, FIG_H = 7.9, 4.45


def new_grid(left=0.025, bottom=0.04):
    fig = plt.figure(figsize=(FIG_W, FIG_H), dpi=200)
    gs = GridSpec(2, 2, width_ratios=[1.10, 1.0], height_ratios=[1.0, 0.21],
                  left=left, right=0.985, bottom=bottom, top=0.93,
                  wspace=0.10, hspace=0.18)
    return fig, gs


def bbox(alpha=0.82):
    return dict(facecolor="white", alpha=alpha, edgecolor="none", pad=1.2)


def draw_card(ax, title, lines, footer, y0=0.775, dy=0.106, fs=8.4, fsf=7.2):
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


def draw_clock(ax, highlight=None, label=None, point=None, frames=False):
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
    if frames:
        for k in range(150):
            x = np.pi * k / 149.0
            ax.plot([x, x], [-0.075, 0.075], color=SLATE, lw=0.45,
                    alpha=0.55, zorder=2)
        for k in (0, 37, 74, 95):
            x = np.pi * k / 149.0
            ax.plot([x], [0.0], "o", color=AMBER, ms=4.4, mec="white",
                    mew=0.5, zorder=6)
    if highlight is not None:
        a, b = highlight
        ax.plot([a, b], [0.0, 0.0], color=AMBER, lw=3.0,
                solid_capstyle="round", zorder=5)
        for x in (a, b):
            ax.plot([x], [0.0], "o", color=AMBER, ms=5.6, mec="white",
                    mew=0.6, zorder=6)
    if point is not None:
        ax.plot([point], [0.0], "o", color=AMBER, ms=6.5, mec="white",
                mew=0.7, zorder=6)
    if label:
        if highlight is not None:
            xc = 0.5 * (highlight[0] + highlight[1])
        elif point is not None:
            xc = point
        else:
            xc = np.pi / 2
        ax.text(xc, 0.62, label, fontsize=7.9, color=AMBER, ha="center", va="bottom")


# ------------------------------------------------------------ meridian panel
def draw_meridian(ax, eta_now, title):
    R = float(anim.R_eta(eta_now))
    rs = float(np.sqrt(R * R + A * A))
    inside = R < RP
    XL = 4.85
    ax.set_xlim(-XL, XL); ax.set_ylim(-XL * 0.96, XL * 0.96)
    ax.set_aspect("equal"); ax.axis("off")
    ax.set_title(title, fontsize=9.2, color=NAVY, pad=4)

    th = np.linspace(0.0, np.pi, 300)
    rE = M + np.sqrt(M**2 - A**2 * np.cos(th)**2)
    rhoE = np.sqrt(rE**2 + A**2) * np.sin(th)
    zE = rE * np.cos(th)
    rhoH = RHO_H * np.sin(th)
    zH = RP * np.cos(th)
    for sgn in (1.0, -1.0):
        ax.fill(np.concatenate([sgn * rhoE, sgn * rhoH[::-1]]),
                np.concatenate([zE, zH[::-1]]), color=SOFTT, lw=0, zorder=1)
        ax.plot(sgn * rhoE, zE, color=TEAL, lw=1.05,
                ls=(0, (5.0, 2.0, 1.4, 2.0)), zorder=5)
    ax.add_patch(Ellipse((0, 0), 2 * RHO_H, 2 * RP, facecolor=DARK, alpha=0.95,
                         edgecolor="none", zorder=2))
    ax.add_patch(Ellipse((0, 0), 2 * RHO_H, 2 * RP, fill=False, edgecolor=NAVY,
                         lw=1.35, ls=(0, (4.5, 2.5)), zorder=6))

    # star region r <= R(eta), radial gradient in normalised elliptical radius
    if R > 0.03:
        N = 320
        g = np.linspace(-1.0, 1.0, N)
        Xg, Yg = np.meshgrid(g, g)
        Q = np.sqrt(Xg * Xg + Yg * Yg)
        rgba = STAR_CMAP(np.clip(Q, 0.0, 1.0))
        if inside:
            rgba[..., 0] *= 0.72
            rgba[..., 1] *= 0.38
            rgba[..., 2] *= 0.26
        rel = max(0.035, 0.03 + 0.02 / max(rs, 0.2))
        rgba[..., 3] = np.clip((1.0 - Q) / rel, 0.0, 1.0)
        ax.imshow(rgba, extent=(-rs, rs, -R, R), origin="lower",
                  interpolation="bilinear", zorder=3, aspect="equal")
        ax.add_patch(Ellipse((0, 0), 2 * rs, 2 * R, fill=False, edgecolor=AMBER,
                             lw=1.7, zorder=4))
    ax.plot([-A, A], [0, 0], "o", color="#7F1D1D", ms=4.6, mec="white", mew=0.6, zorder=7)
    ax.plot([0, 0], [-4.4, 4.2], color=SLATE, lw=0.6, alpha=0.28, zorder=0)

    ax.annotate("horizon $r_+$", xy=(RHO_H * 0.707, RP * 0.707),
                xytext=(2.30, 3.05), fontsize=7.6, color=NAVY, ha="left",
                va="center", zorder=8, bbox=bbox(),
                arrowprops=dict(arrowstyle="->", color=NAVY, lw=1.0))
    ax.annotate("ergosphere $r_E(\\theta)$", xy=(-rhoE[195], zE[195]),
                xytext=(-4.65, -2.75), fontsize=7.6, color=TEAL, ha="left",
                va="center", zorder=8, bbox=bbox(),
                arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.0))
    ax.annotate("ring $\\rho=a$", xy=(-A, 0.0),
                xytext=(-4.65, 1.35), fontsize=7.6, color="#7F1D1D", ha="left",
                va="center", zorder=8, bbox=bbox(),
                arrowprops=dict(arrowstyle="->", color="#7F1D1D", lw=1.0, shrinkB=3))
    ax.annotate("star surface $R(\\eta)$",
                xy=(-rs * np.sin(np.pi / 4), R * np.cos(np.pi / 4)),
                xytext=(-4.65, 3.05), fontsize=7.6, color=AMBER, ha="left",
                va="center", zorder=8, bbox=bbox(),
                arrowprops=dict(arrowstyle="->", color=AMBER, lw=1.0))
    ax.text(-4.65, 4.58, f"$R/M = {R:.3f}$", fontsize=8.0, color=NAVY, va="top", zorder=8)
    ax.text(-4.65, 4.12, f"$\\rho_s/M = {rs:.3f}$", fontsize=8.0, color=SLATE,
            va="top", zorder=8)
    ax.text(0.14, 4.58, "spin axis", fontsize=6.8, color=SLATE, ha="left",
            va="top", zorder=8)
    ax.text(0.0, -4.45, r"$\rho/M$", fontsize=7.0, color=SLATE, ha="center",
            va="bottom", zorder=8)
    ax.text(-4.80, 0.0, r"$z/M$", fontsize=7.0, color=SLATE, ha="center",
            va="center", rotation=90, zorder=8)


# ------------------------------------------------------------ Phase I
def figure_phase1():
    fig, gs = new_grid()
    axA = fig.add_subplot(gs[:, 0]); axB = fig.add_subplot(gs[0, 1]); axC = fig.add_subplot(gs[1, 1])
    draw_meridian(axA, 0.0, "(a) meridional slice at $\\eta=0$: initial rotating star")
    draw_card(axB, "Phase I data ($\\eta=0$)", [
        r"$M=1,\quad a/M=0.8$",
        r"$r_+=1.6M,\quad r_-=0.4M$",
        r"$R(0)=R_0=4M,\quad \rho_s=4.079M$",
        r"$r_E(\pi/2)=2M,\quad \rho_E=2.154M$",
        r"$\Omega_H=0.25/M,\quad \kappa=0.1875/M$",
        r"$A=12.8\pi M^2,\quad T_H=0.02984/M$",
        r"ring: $r=0,\ \theta=\pi/2\Rightarrow\rho=a=0.8M$",
    ], "Kerr exterior exact; star surface $r=R(\\eta)$ modeled")
    draw_clock(axC, point=0.0, label="Phase I (here)")
    fig.savefig(os.path.join(HERE, "kerr_collapse_figures", "kerr_phase1_initial.pdf"))
    fig.savefig(os.path.join(HERE, "kerr_collapse_figures", "kerr_phase1_initial.png"), dpi=200)
    plt.close(fig)


# ------------------------------------------------------------ Phase II
def figure_phase2():
    fig, gs = new_grid()
    axA = fig.add_subplot(gs[:, 0]); axB = fig.add_subplot(gs[0, 1]); axC = fig.add_subplot(gs[1, 1])
    draw_meridian(axA, np.pi / 2, "(b) meridional slice at $\\eta=\\pi/2$: equator meets ergosphere")
    draw_card(axB, "Phase II data ($\\eta=\\pi/2$)", [
        r"$R(\eta)=4M\cos^2(\eta/2)$",
        r"$R=2M,\quad \rho_s=2.154M$",
        r"$\rho_s=\sqrt{R^2+a^2}=\rho_E$ at the equator",
        r"$1/\alpha(R)=2.872$",
        r"$\omega(R)/\Omega_H=0.606$",
        r"ergosphere $r_E(\theta)=M+\sqrt{M^2-a^2\cos^2\theta}$",
        r"frames: $k=74$ outside, $k=75$ inside",
    ], "star equator crosses the ergosphere at $\\eta=\\pi/2$")
    draw_clock(axC, highlight=(0.0, np.pi / 2), label="Phase II (here)")
    fig.savefig(os.path.join(HERE, "kerr_collapse_figures", "kerr_phase2_ergosphere.pdf"))
    fig.savefig(os.path.join(HERE, "kerr_collapse_figures", "kerr_phase2_ergosphere.png"), dpi=200)
    plt.close(fig)


# ------------------------------------------------------------ Phase III
def figure_phase3():
    fig, gs = new_grid()
    axA = fig.add_subplot(gs[:, 0]); axB = fig.add_subplot(gs[0, 1]); axC = fig.add_subplot(gs[1, 1])
    draw_meridian(axA, ETAH, "(c) meridional slice at $\\eta=\\eta_h$: surface meets the horizon")
    draw_card(axB, "Phase III data ($\\eta_h=1.77215$)", [
        r"$\eta_h=2\arccos\sqrt{r_+/(4M)}=2\arccos\sqrt{2/5}$",
        r"$R=r_+=1.6M,\quad \rho_s=\rho_h=1.789M$",
        r"$1/\alpha(R)\to\infty,\quad \omega(R)/\Omega_H=1$",
        r"$\Omega_H=a/(2Mr_+)=0.25/M$",
        r"horizon ellipse: $\rho^2/(r_+^2+a^2)+z^2/r_+^2=1$",
        r"$k_h=149\,\eta_h/\pi=84.05$",
        r"$k=84$: $R=1.6016$; $k=85$: $R=1.5615$",
    ], "surface crosses $r_+$ between frames 84 and 85")
    draw_clock(axC, highlight=(np.pi / 2, ETAH), label="Phase III (here)")
    fig.savefig(os.path.join(HERE, "kerr_collapse_figures", "kerr_phase3_horizon.pdf"))
    fig.savefig(os.path.join(HERE, "kerr_collapse_figures", "kerr_phase3_horizon.png"), dpi=200)
    plt.close(fig)


# ------------------------------------------------------------ Phase IV
def figure_phase4():
    fig, gs = new_grid()
    axA = fig.add_subplot(gs[:, 0]); axB = fig.add_subplot(gs[0, 1]); axC = fig.add_subplot(gs[1, 1])
    draw_meridian(axA, 3 * np.pi / 4, "(d) meridional slice at $\\eta=3\\pi/4$: star inside the horizon")
    draw_card(axB, "Phase IV data ($\\eta=3\\pi/4$)", [
        r"$R=(2-\sqrt{2})M=0.586M$",
        r"$\rho_s=0.992M$",
        r"$R<r_+=1.6M$: star inside the horizon",
        r"ring: $r=0,\ \theta=\pi/2\Rightarrow\rho=a=0.8M$",
        r"at $\eta=\pi$: $R=0,\ \rho_s=a$ (disk)",
        r"no signal escapes for $R\leq r_+$",
        r"$k=95$ ($\eta=2.003$): $R=1.162M$",
    ], "star flattens onto the disk $r=0$ bounded by the ring")
    draw_clock(axC, highlight=(ETAH, np.pi), label="Phase IV (here)")
    fig.savefig(os.path.join(HERE, "kerr_collapse_figures", "kerr_phase4_ring.pdf"))
    fig.savefig(os.path.join(HERE, "kerr_collapse_figures", "kerr_phase4_ring.png"), dpi=200)
    plt.close(fig)


# ------------------------------------------------------------ Phase V
def figure_phase5():
    fig, gs = new_grid(left=0.095, bottom=0.105)
    gsL = GridSpecFromSubplotSpec(2, 1, subplot_spec=gs[:, 0],
                                  height_ratios=[2.55, 1.0], hspace=0.55)
    axR = fig.add_subplot(gsL[0, 0]); axW = fig.add_subplot(gsL[1, 0], sharex=axR)
    axB = fig.add_subplot(gs[0, 1]); axC = fig.add_subplot(gs[1, 1])

    R = RP + np.geomspace(1e-5, 6.0 - RP, 700)
    Z = 1.0 / anim.alpha_eq(R)
    W = anim.omega_eq(R) / OMH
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
    axR.set_ylabel(r"$1/\alpha$   (ZAMO redshift)", fontsize=8, labelpad=1.5)
    axR.set_title("(e) equatorial Kerr functions", fontsize=9.2, color=NAVY, pad=4)
    axR.tick_params(labelbottom=False)
    axR.plot(R[m], Z[m], color=NAVY, lw=1.45, zorder=4)
    axR.axhline(1.0, color=RULE, lw=0.6, zorder=0)
    for e, tx, ty in [(0.0, 4.08, 1.58), (np.pi / 4, 3.32, 1.78),
                      (np.pi / 2, 2.10, 3.35)]:
        rr = float(R0 * np.cos(e / 2.0)**2)
        zz = 1.0 / float(anim.alpha_eq(rr))
        axR.plot([rr], [zz], "o", color=AMBER, ms=4.8, mec="white", mew=0.7, zorder=8)
        lab = "0" if e == 0 else (r"\pi/4" if abs(e - np.pi / 4) < 1e-6 else r"\pi/2")
        axR.text(tx, ty, rf"$\eta={lab}$", fontsize=7.0, color=AMBER, ha="left", va="bottom")
    axW.set_ylim(0.0, 1.06)
    axW.set_ylabel(r"$\omega/\Omega_H$", fontsize=8, labelpad=2)
    axW.set_xlabel(r"$r/M$   (equatorial Boyer–Lindquist radius)", fontsize=8, labelpad=1.5)
    axW.plot(R, W, color=TEAL, lw=1.4, zorder=4)
    for e in (0.0, np.pi / 4, np.pi / 2):
        rr = float(R0 * np.cos(e / 2.0)**2)
        ww = float(anim.omega_eq(rr) / OMH)
        axW.plot([rr], [ww], "o", color=AMBER, ms=4.6, mec="white", mew=0.7, zorder=8)
    draw_card(axB, "Phase V: quantities at infinity", [
        r"$\omega=-g_{t\phi}/g_{\phi\phi}=2Mar/\mathcal{A}$",
        r"$\alpha=\sqrt{\Sigma\Delta/\mathcal{A}}$",
        r"$1+z=1/\alpha$ (ZAMO, $L=0$ photon)",
        r"$1/\alpha(4M)=1.401,\quad \omega(4M)/\Omega_H=0.094$",
        r"$1/\alpha(2M)=2.872,\quad \omega(2M)/\Omega_H=0.606$",
        r"$r\to r_+$: $1/\alpha\to\infty,\ \omega/\Omega_H\to 1$",
        r"photon orbits: $1.811M$ (pro), $3.819M$ (ret)",
    ], "ZAMO redshift and frame dragging (exact Kerr)")
    draw_clock(axC, highlight=(0.0, ETAH), label="Phase V (here)")
    fig.savefig(os.path.join(HERE, "kerr_collapse_figures", "kerr_phase5_observables.pdf"))
    fig.savefig(os.path.join(HERE, "kerr_collapse_figures", "kerr_phase5_observables.png"), dpi=200)
    plt.close(fig)


# ------------------------------------------------------------ Phase VI
def figure_phase6():
    fig, gs = new_grid(left=0.095, bottom=0.105)
    gsL = GridSpecFromSubplotSpec(2, 1, subplot_spec=gs[:, 0],
                                  height_ratios=[1.45, 1.0], hspace=0.55)
    axT = fig.add_subplot(gsL[0, 0]); axP = fig.add_subplot(gsL[1, 0])
    axB = fig.add_subplot(gs[0, 1]); axC = fig.add_subplot(gs[1, 1])

    ee = np.linspace(0.0, np.pi, 800)
    ks = np.arange(150)
    etas = np.pi * ks / 149.0
    axT.set_xlim(0.0, np.pi); axT.set_ylim(0.0, 4.4)
    for s in ("top", "right"):
        axT.spines[s].set_visible(False)
    for s in ("left", "bottom"):
        axT.spines[s].set_color(RULE)
    axT.tick_params(labelsize=7.2, length=2.5, pad=1.5)
    axT.plot(ee, 4.0 * np.cos(ee / 2.0)**2, color=AMBER, lw=1.2, zorder=3)
    axT.plot(ee, np.sqrt((4.0 * np.cos(ee / 2.0)**2)**2 + A**2), color=SLATE, lw=1.0, zorder=3)
    axT.plot(etas, 4.0 * np.cos(etas / 2.0)**2, "o", color=NAVY, ms=1.5, zorder=4)
    for e in (0.0, np.pi / 4, np.pi / 2):
        rr = float(4.0 * np.cos(e / 2.0)**2)
        axT.plot([e], [rr], "o", color=AMBER, ms=4.8, mec="white", mew=0.7, zorder=6)
    axT.axvline(ETAH, color=NAVY, lw=0.9, ls=(0, (3.5, 2.2)), zorder=1)
    axT.axvline(np.pi / 2, color=TEAL, lw=0.9, ls=(0, (5.0, 2.0, 1.4, 2.0)), zorder=1)
    axT.text(0.985, 0.93, r"$N=150$,  $\Delta\eta=\pi/149$", transform=axT.transAxes,
             ha="right", va="top", fontsize=7.0, color=NAVY, bbox=bbox(0.72))
    axT.text(0.985, 0.80, r"$R/M$ (amber),  $\rho_s/M$ (slate)", transform=axT.transAxes,
             ha="right", va="top", fontsize=6.8, color=SLATE)
    axT.set_ylabel(r"$R/M,\ \rho_s/M$", fontsize=7.8, labelpad=2)
    axT.set_title("(f) frame sampling of the collapse", fontsize=9.2, color=NAVY, pad=4)
    axT.tick_params(labelbottom=False)

    axP.set_xlim(0.0, np.pi); axP.set_ylim(0.0, 2.0 * np.pi + 0.4)
    for s in ("top", "right"):
        axP.spines[s].set_visible(False)
    for s in ("left", "bottom"):
        axP.spines[s].set_color(RULE)
    axP.tick_params(labelsize=7.2, length=2.5, pad=1.5)
    axP.plot(ee, 2.0 * ee, color=NAVY, lw=1.2, zorder=3)
    axP.plot(etas, 2.0 * etas, "o", color=NAVY, ms=1.4, zorder=4)
    for e in (0.0, np.pi / 4, np.pi / 2):
        axP.plot([e], [2.0 * e], "o", color=AMBER, ms=4.6, mec="white", mew=0.7, zorder=6)
    axP.set_yticks([0, np.pi, 2 * np.pi])
    axP.set_yticklabels(["0", r"$\pi$", r"$2\pi$"])
    axP.set_xticks([0.0, np.pi / 4, np.pi / 2, np.pi])
    axP.set_xticklabels(["0", r"$\pi/4$", r"$\pi/2$", r"$\pi$"])
    axP.set_xlabel(r"$\eta$", fontsize=8, labelpad=1.5)
    axP.set_ylabel(r"$\phi_{\rm rot}=2\eta$", fontsize=7.8, labelpad=2)

    draw_card(axB, "Phase VI: frame sampling", [
        r"$\eta_k=\pi k/(N-1),\quad k=0,1,\dots,N-1$",
        r"$N=150,\quad \Delta\eta=\pi/149=0.02108$",
        r"GIF 25 fps (40 ms/frame); MP4 25 fps, 6 s",
        r"poster frames $k=0,37,74,95$",
        r"$\eta=0,\ 0.780,\ 1.560,\ 2.003$",
        r"ergosphere crossing at $k=74.5$",
        r"horizon crossing at $k_h=84.05$",
    ], "each frame evaluates the Kerr functions and $R(\\eta_k)$")
    draw_clock(axC, frames=True, label="Phase VI (here)")
    fig.savefig(os.path.join(HERE, "kerr_collapse_figures", "kerr_phase6_sampling.pdf"))
    fig.savefig(os.path.join(HERE, "kerr_collapse_figures", "kerr_phase6_sampling.png"), dpi=200)
    plt.close(fig)


if __name__ == "__main__":
    figure_phase1()
    figure_phase2()
    figure_phase3()
    figure_phase4()
    figure_phase5()
    figure_phase6()
    print("wrote six Kerr phase figures")
