#!/usr/bin/env python3
"""Phase I-VI figures for the Kerr-Newman collapse companion paper."""
import os, sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec, GridSpecFromSubplotSpec
from matplotlib.patches import FancyBboxPatch, Ellipse, Circle

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import kn_collapse_animation as anim

NAVY = "#1B2A49"; TEAL = "#0F766E"; AMBER = "#B45309"; SLATE = "#4B5563"
SOFTA = "#FDF6E7"; RULE = "#CBD5E1"
FIG_W, FIG_H = 7.9, 4.45


def new_grid(left=0.025, bottom=0.04):
    fig = plt.figure(figsize=(FIG_W, FIG_H), dpi=200)
    gs = GridSpec(2, 2, width_ratios=[1.10, 1.0], height_ratios=[1.0, 0.21],
                  left=left, right=0.985, bottom=bottom, top=0.93,
                  wspace=0.10, hspace=0.18)
    return fig, gs


def bbox(alpha=0.82):
    return dict(facecolor="white", alpha=alpha, edgecolor="none", pad=1.2)


def draw_card(ax, title, lines, footer, y0=0.775, dy=0.106, fs=8.2, fsf=7.2):
    ax.set_xlim(0, 1); ax.set_ylim(0, 1); ax.axis("off")
    ax.add_patch(FancyBboxPatch((0.015, 0.02), 0.97, 0.93,
                                boxstyle="round,pad=0.012,rounding_size=0.03",
                                facecolor=SOFTA, edgecolor=AMBER, lw=0.9, zorder=1))
    ax.text(0.5, 0.90, title, fontsize=9.4, color=NAVY, fontweight="bold",
            ha="center", va="center", zorder=3)
    for k, s in enumerate(lines):
        ax.text(0.07, y0 - k * dy, s, fontsize=fs, color=NAVY, ha="left", va="center", zorder=3)
    ax.text(0.5, 0.055, footer, fontsize=fsf, color=SLATE, ha="center", va="center", zorder=3)


def draw_clock(ax, highlight=None, label=None, point=None, frames=False):
    ax.set_xlim(-0.35, 3.45); ax.set_ylim(-0.88, 0.95); ax.axis("off")
    ax.annotate("", xy=(3.30, 0.0), xytext=(-0.10, 0.0),
                arrowprops=dict(arrowstyle="-|>", color=SLATE, lw=1.0))
    ticks = [(0.0, "0", -0.24), (anim.ETA_E, r"$\eta_E$", -0.55),
             (anim.ETA_HP, r"$\eta_+$", -0.24), (anim.ETA_HM, r"$\eta_-$", -0.24),
             (np.pi, r"$\pi$", -0.24)]
    for x, lab, y in ticks:
        ax.plot([x], [0.0], "o", color=NAVY, ms=3.4, zorder=4)
        ax.text(x, y, lab, fontsize=7.4, color=NAVY, ha="center", va="top")
    for x, lab in [(0.0, "I"), (0.5*anim.ETA_E, "II"),
                   (0.5*(anim.ETA_E+anim.ETA_HP), "III"),
                   (0.5*(anim.ETA_HP+np.pi), "IV")]:
        ax.text(x, 0.34, lab, fontsize=7.3, color=SLATE, ha="center", va="bottom")
    if frames:
        for k in range(150):
            x = np.pi * k / 149.0
            ax.plot([x, x], [-0.075, 0.075], color=SLATE, lw=0.45, alpha=0.55, zorder=2)
        for k in (0, 45, 79, 110):
            x = np.pi * k / 149.0
            ax.plot([x], [0.0], "o", color=AMBER, ms=4.4, mec="white", mew=0.5, zorder=6)
    if highlight is not None:
        a, b = highlight
        ax.plot([a, b], [0.0, 0.0], color=AMBER, lw=3.0, solid_capstyle="round", zorder=5)
        for x in (a, b):
            ax.plot([x], [0.0], "o", color=AMBER, ms=5.6, mec="white", mew=0.6, zorder=6)
    if point is not None:
        ax.plot([point], [0.0], "o", color=AMBER, ms=6.5, mec="white", mew=0.7, zorder=6)
    if label:
        xc = 0.5*(highlight[0]+highlight[1]) if highlight is not None else (
             point if point is not None else np.pi/2)
        ax.text(xc, 0.62, label, fontsize=7.9, color=AMBER, ha="center", va="bottom")


def draw_meridian_phase(ax, eta_now, title):
    R = float(anim.R_eta(eta_now)); rs = float(anim.rho_s(eta_now))
    inside = R < anim.RP
    ax.set_xlim(-4.85, 4.85); ax.set_ylim(-4.66, 4.66)
    ax.set_aspect("equal"); ax.axis("off")
    ax.set_title(title, fontsize=9.2, color=NAVY, pad=4)
    ax.plot([0.0, 0.0], [-4.5, 4.3], color=SLATE, lw=0.6, alpha=0.28, zorder=0)
    for sgn in (1.0, -1.0):
        ax.fill(np.concatenate([sgn*anim._RHO_E, sgn*anim._RHO_H[::-1]]),
                np.concatenate([anim._Z_E, anim._Z_H[::-1]]), color=anim.SOFTTEAL, lw=0, zorder=1)
        ax.plot(sgn*anim._RHO_E, anim._Z_E, color=TEAL, lw=1.05,
                ls=(0, (5.0, 2.0, 1.4, 2.0)), zorder=5)
    ax.add_patch(Ellipse((0, 0), 2*anim.RHO_H, 2*anim.RP, facecolor="#0B1220",
                         alpha=0.95, edgecolor="none", zorder=2))
    ax.add_patch(Ellipse((0, 0), 2*anim.RHO_M, 2*anim.RM, fill=False, edgecolor=TEAL,
                         lw=1.0, ls=(0, (2.2, 1.8)), zorder=2.5))
    ax.add_patch(Ellipse((0, 0), 2*anim.RHO_H, 2*anim.RP, fill=False, edgecolor=NAVY,
                         lw=1.35, ls=(0, (4.5, 2.5)), zorder=6))
    if R > 0.03:
        rel = max(0.035, 0.03 + 0.02/max(rs, 0.2))
        rgba = anim.star_rgba(anim._QG, rel, dim=inside)
        ax.imshow(rgba, extent=(-rs, rs, -R, R), origin="lower",
                  interpolation="bilinear", zorder=3, aspect="equal")
        ax.add_patch(Ellipse((0, 0), 2*rs, 2*R, fill=False, edgecolor=AMBER, lw=1.7, zorder=4))
    ax.plot([-anim.A_SPIN, anim.A_SPIN], [0, 0], "o", color="#7F1D1D", ms=4.6,
            mec="white", mew=0.6, zorder=7)
    bb = bbox()
    ax.annotate("horizon $r_+$", xy=(anim.RHO_H*0.707, anim.RP*0.707),
                xytext=(2.30, 3.05), fontsize=7.6, color=NAVY, ha="left", va="center",
                zorder=8, bbox=bb, arrowprops=dict(arrowstyle="->", color=NAVY, lw=1.0))
    ax.annotate("inner horizon $r_-$", xy=(-anim.RHO_M*0.707, anim.RM*0.707),
                xytext=(-4.65, 1.25), fontsize=7.4, color=TEAL, ha="left", va="center",
                zorder=8, bbox=bb, arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.9))
    ax.annotate("ergosphere", xy=(-anim._RHO_E[195], anim._Z_E[195]),
                xytext=(-4.65, -2.75), fontsize=7.6, color=TEAL, ha="left", va="center",
                zorder=8, bbox=bb, arrowprops=dict(arrowstyle="->", color=TEAL, lw=1.0))
    ax.annotate("ring $\\rho=a$", xy=(anim.A_SPIN, 0.0),
                xytext=(2.55, -1.05), fontsize=7.6, color="#7F1D1D", ha="left", va="center",
                zorder=8, bbox=bb, arrowprops=dict(arrowstyle="->", color="#7F1D1D", lw=1.0, shrinkB=3))
    ax.annotate("star surface $R(\\eta)$", xy=(-rs*np.sin(np.pi/4), R*np.cos(np.pi/4)),
                xytext=(-4.65, 3.55), fontsize=7.6, color=AMBER, ha="left", va="center",
                zorder=8, bbox=bb, arrowprops=dict(arrowstyle="->", color=AMBER, lw=1.0))
    ax.text(-4.65, 4.55, f"$R/M = {R:.3f}$", fontsize=8.2, color=NAVY, va="top", zorder=8)
    ax.text(-4.65, 4.10, f"$\\rho_s/M = {rs:.3f}$", fontsize=8.2, color=SLATE, va="top", zorder=8)
    ax.text(0.14, 4.55, "spin axis", fontsize=6.8, color=SLATE, ha="left", va="top", zorder=8)


# ------------------------------------------------------------------ Phase I
def figure_phase1():
    fig, gs = new_grid()
    axA = fig.add_subplot(gs[:, 0]); axB = fig.add_subplot(gs[0, 1]); axC = fig.add_subplot(gs[1, 1])
    draw_meridian_phase(axA, 0.0, "(a) meridional slice at $\\eta=0$: initial rotating charged star")
    draw_card(axB, "Phase I data ($\\eta=0$)", [
        r"$M=1,\quad a/M=0.6,\quad Q/M=0.6$",
        r"$r_\pm=1.529M,\ 0.471M$",
        r"$\Omega_H=0.2224/M,\quad \kappa=0.1961/M$",
        r"$\Phi_H=0.3400,\quad A=33.908M^2$",
        r"$\rho_h=1.643M,\quad \rho_E=1.897M$",
        r"$R_0=4M,\quad \rho_s=4.045M$",
        r"$1/\alpha(R_0)=1.377,\ \omega/\Omega_H=0.078$",
    ], "exact KN exterior; oblate-spheroid star model")
    draw_clock(axC, point=0.0, label="Phase I (here)")
    fig.savefig(os.path.join(HERE, "kn_collapse_figures", "kn_phase1_initial.pdf"))
    fig.savefig(os.path.join(HERE, "kn_collapse_figures", "kn_phase1_initial.png"), dpi=200)
    plt.close(fig)


# ------------------------------------------------------------------ Phase II
def figure_phase2():
    fig, gs = new_grid()
    axA = fig.add_subplot(gs[:, 0]); axB = fig.add_subplot(gs[0, 1]); axC = fig.add_subplot(gs[1, 1])
    draw_meridian_phase(axA, anim.ETA_E, "(b) at $\\eta=\\eta_E$: equator meets the ergosphere")
    draw_card(axB, "Phase II data ($\\eta_E=1.67096$)", [
        r"$R=1.8M,\quad \rho_s=1.897M=\rho_E$",
        r"$1/\alpha(R)=3.317$",
        r"$\omega(R)/\Omega_H=0.681$",
        r"$k_E=149\,\eta_E/\pi=79.25$",
        r"$R(\eta)=4M\cos^2(\eta/2)$",
        r"$\rho_s=\sqrt{R^2+a^2}$",
        r"$r_E(\pi/2)=1.8M$",
    ], "star equator crosses the ergosphere at $\\eta_E$")
    draw_clock(axC, highlight=(0.0, anim.ETA_E), label="Phase II (here)")
    fig.savefig(os.path.join(HERE, "kn_collapse_figures", "kn_phase2_ergosphere.pdf"))
    fig.savefig(os.path.join(HERE, "kn_collapse_figures", "kn_phase2_ergosphere.png"), dpi=200)
    plt.close(fig)


# ------------------------------------------------------------------ Phase III
def figure_phase3():
    fig, gs = new_grid()
    axA = fig.add_subplot(gs[:, 0]); axB = fig.add_subplot(gs[0, 1]); axC = fig.add_subplot(gs[1, 1])
    draw_meridian_phase(axA, anim.ETA_HP, "(c) at $\\eta=\\eta_+$: surface meets the outer horizon")
    draw_card(axB, "Phase III data ($\\eta_+=1.80845$)", [
        r"$R=r_+=1.529M,\quad \rho_s=\rho_h=1.643M$",
        r"$1/\alpha(R)\to\infty,\quad \omega(R)/\Omega_H=1$",
        r"$k_+=149\,\eta_+/\pi=85.77$",
        r"$\eta_+=2\arccos\sqrt{r_+/(4M)}$",
        r"$\rho_h=\sqrt{r_+^2+a^2}$",
        r"$r_+ - r_- = 1.058M$",
        r"star surface equals horizon ellipse",
    ], "surface crosses the outer horizon $r_+$")
    draw_clock(axC, highlight=(anim.ETA_E, anim.ETA_HP), label="Phase III (here)")
    fig.savefig(os.path.join(HERE, "kn_collapse_figures", "kn_phase3_outer.pdf"))
    fig.savefig(os.path.join(HERE, "kn_collapse_figures", "kn_phase3_outer.png"), dpi=200)
    plt.close(fig)


# ------------------------------------------------------------------ Phase IV
def figure_phase4():
    fig, gs = new_grid()
    axA = fig.add_subplot(gs[:, 0]); axB = fig.add_subplot(gs[0, 1]); axC = fig.add_subplot(gs[1, 1])
    draw_meridian_phase(axA, 2.70, "(d) at $\\eta=2.70$: inside the inner horizon")
    draw_card(axB, "Phase IV data ($\\eta=2.70$)", [
        r"$R=0.192M,\quad \rho_s=0.630M$",
        r"$R<r_- = 0.471M$: inside both horizons",
        r"inner horizon crossed at $\eta_-=2.44118$",
        r"$k_-=149\,\eta_-/\pi=115.78$",
        r"at $\eta=\pi$: $R=0,\ \rho_s=a=0.6M$",
        r"ring: $r=0,\ \theta=\pi/2$",
        r"$1/\alpha$ undefined; no signal escapes",
    ], "star flattens onto the disk bounded by the ring")
    draw_clock(axC, highlight=(anim.ETA_HP, np.pi), label="Phase IV (here)")
    fig.savefig(os.path.join(HERE, "kn_collapse_figures", "kn_phase4_inner.pdf"))
    fig.savefig(os.path.join(HERE, "kn_collapse_figures", "kn_phase4_inner.png"), dpi=200)
    plt.close(fig)


# ------------------------------------------------------------------ Phase V
def figure_phase5():
    fig, gs = new_grid(left=0.095, bottom=0.10)
    gsL = GridSpecFromSubplotSpec(2, 1, subplot_spec=gs[:, 0],
                                  height_ratios=[2.55, 1.0], hspace=0.55)
    axR = fig.add_subplot(gsL[0, 0]); axW = fig.add_subplot(gsL[1, 0], sharex=axR)
    axB = fig.add_subplot(gs[0, 1]); axC = fig.add_subplot(gs[1, 1])
    for ax in (axR, axW):
        ax.set_xlim(1.42, 6.0)
        for s in ("top", "right"):
            ax.spines[s].set_visible(False)
        for s in ("left", "bottom"):
            ax.spines[s].set_color(RULE)
        ax.tick_params(labelsize=7.2, length=2.5, pad=1.5)
        ax.axvspan(1.42, anim.RP, color="#E2E8F0", alpha=0.55, lw=0, zorder=0)
        ax.axvline(anim.RP, color=NAVY, lw=1.1, ls=(0, (4.0, 2.4)), zorder=2)
        ax.axvline(anim.R_E_EQ, color=TEAL, lw=0.95, ls=(0, (5.0, 2.0, 1.4, 2.0)), zorder=2)
    axR.set_yscale("log"); axR.set_ylim(1.0, 1000.0)
    axR.set_ylabel(r"$1/\alpha$   (ZAMO redshift)", fontsize=8, labelpad=1.5)
    axR.set_title("(e) equatorial Kerr–Newman functions", fontsize=9.2, color=NAVY, pad=4)
    axR.tick_params(labelbottom=False)
    axR.plot(anim.R_GRID[anim.W_MASK], anim.Z_GRID[anim.W_MASK], color=NAVY, lw=1.45, zorder=4)
    axW.set_ylim(0.0, 1.06)
    axW.set_ylabel(r"$\omega/\Omega_H$", fontsize=8, labelpad=2)
    axW.set_xlabel(r"$r/M$   (equatorial Boyer–Lindquist radius)", fontsize=8, labelpad=1.5)
    axW.plot(anim.R_GRID, anim.W_GRID, color=TEAL, lw=1.4, zorder=4)
    for e in (0.0, np.pi / 4, anim.ETA_E):
        rr = float(anim.R_eta(e))
        if rr > anim.RP:
            zz = 1.0 / float(anim.alpha_eq(rr))
            axR.plot([rr], [zz], "o", color=AMBER, ms=4.8, mec="white", mew=0.7, zorder=8)
            axW.plot([rr], [float(anim.omega_eq(rr)/anim.OM_H)], "o", color=AMBER, ms=4.6,
                     mec="white", mew=0.7, zorder=8)
    draw_card(axB, "Phase V: quantities at infinity", [
        r"$\omega=a(2Mr-Q^2)/\mathcal{A}$",
        r"$\alpha=\sqrt{\Sigma\Delta/\mathcal{A}}$",
        r"$1+z=1/\alpha$ (ZAMO, $L=0$ photon)",
        r"$1/\alpha(4M)=1.377,\quad \omega/\Omega_H=0.078$",
        r"$1/\alpha(1.8M)=3.317,\quad \omega/\Omega_H=0.681$",
        r"$r\to r_+$: $1/\alpha\to\infty,\ \omega/\Omega_H\to 1$",
        r"$\Omega_H=a/(r_+^2+a^2)=0.2224/M$",
    ], "ZAMO redshift and frame dragging (exact KN)")
    draw_clock(axC, highlight=(0.0, anim.ETA_HP), label="Phase V (here)")
    fig.savefig(os.path.join(HERE, "kn_collapse_figures", "kn_phase5_observables.pdf"))
    fig.savefig(os.path.join(HERE, "kn_collapse_figures", "kn_phase5_observables.png"), dpi=200)
    plt.close(fig)


# ------------------------------------------------------------------ Phase VI
def figure_phase6():
    fig, gs = new_grid(left=0.095, bottom=0.10)
    gsL = GridSpecFromSubplotSpec(2, 1, subplot_spec=gs[:, 0],
                                  height_ratios=[1.35, 1.0], hspace=0.55)
    axT = fig.add_subplot(gsL[0, 0]); axP = fig.add_subplot(gsL[1, 0])
    axB = fig.add_subplot(gs[0, 1]); axC = fig.add_subplot(gs[1, 1])
    ee = np.linspace(0.0, np.pi, 800)
    ks = np.arange(150); etas = np.pi * ks / 149.0
    axT.set_xlim(0.0, np.pi); axT.set_ylim(0.0, 4.5)
    for s in ("top", "right"):
        axT.spines[s].set_visible(False)
    for s in ("left", "bottom"):
        axT.spines[s].set_color(RULE)
    axT.tick_params(labelsize=7.2, length=2.5, pad=1.5, labelbottom=False)
    axT.plot(ee, [anim.R_eta(x) for x in ee], color=AMBER, lw=1.2, zorder=3)
    axT.plot(etas, [anim.R_eta(x) for x in etas], "o", color=NAVY, ms=1.5, zorder=4)
    for k in (0, 45, 79, 110):
        e = np.pi*k/149.0
        axT.plot([e], [anim.R_eta(e)], "o", color=AMBER, ms=4.8, mec="white", mew=0.7, zorder=6)
    for x, col, ls in [(anim.ETA_E, TEAL, (0, (5.0, 2.0, 1.4, 2.0))),
                       (anim.ETA_HP, NAVY, (0, (3.5, 2.2))),
                       (anim.ETA_HM, TEAL, (0, (2.2, 1.8)))]:
        axT.axvline(x, color=col, lw=0.9, ls=ls, zorder=1)
    axT.set_ylabel(r"$R/M$", fontsize=7.8, labelpad=2)
    axT.set_title("(f) frame sampling of the collapse", fontsize=9.2, color=NAVY, pad=4)
    axT.text(0.985, 0.93, r"$N=150$,  $\Delta\eta=\pi/149$", transform=axT.transAxes,
             ha="right", va="top", fontsize=7.0, color=NAVY, bbox=bbox(0.72))

    axP.set_xlim(0.0, np.pi); axP.set_ylim(0.0, 4.5)
    for s in ("top", "right"):
        axP.spines[s].set_visible(False)
    for s in ("left", "bottom"):
        axP.spines[s].set_color(RULE)
    axP.tick_params(labelsize=7.2, length=2.5, pad=1.5)
    axP.plot(ee, [anim.rho_s(x) for x in ee], color=SLATE, lw=1.1, zorder=3)
    axP.plot(etas, [anim.rho_s(x) for x in etas], "o", color=NAVY, ms=1.4, zorder=4)
    for k in (0, 45, 79, 110):
        e = np.pi*k/149.0
        axP.plot([e], [anim.rho_s(e)], "o", color=AMBER, ms=4.6, mec="white", mew=0.7, zorder=6)
    axP.set_xticks([0.0, anim.ETA_HP, anim.ETA_HM, np.pi])
    axP.set_xticklabels(["0", r"$\eta_+$", r"$\eta_-$", r"$\pi$"])
    axP.set_xlabel(r"$\eta$", fontsize=8, labelpad=1.5)
    axP.set_ylabel(r"$\rho_s/M$", fontsize=7.8, labelpad=2)

    draw_card(axB, "Phase VI: frame sampling", [
        r"$\eta_k=\pi k/(N-1),\quad k=0,1,\dots,N-1$",
        r"$N=150,\quad \Delta\eta=\pi/149=0.02108$",
        r"GIF 25 fps (40 ms/frame); MP4 25 fps, 6 s",
        r"poster frames $k=0,45,79,110$",
        r"$\eta=0,\ 0.949,\ 1.666,\ 2.319$",
        r"ergosphere at $k_E=79.25$",
        r"outer horizon at $k_+=85.77$; inner at $k_-=115.78$",
    ], "each frame evaluates $R(\\eta_k)$, $\\rho_s(\\eta_k)$ and the KN functions")
    draw_clock(axC, frames=True, label="Phase VI (here)")
    fig.savefig(os.path.join(HERE, "kn_collapse_figures", "kn_phase6_sampling.pdf"))
    fig.savefig(os.path.join(HERE, "kn_collapse_figures", "kn_phase6_sampling.png"), dpi=200)
    plt.close(fig)


if __name__ == "__main__":
    figure_phase1(); figure_phase2(); figure_phase3()
    figure_phase4(); figure_phase5(); figure_phase6()
    print("wrote six KN phase figures")
