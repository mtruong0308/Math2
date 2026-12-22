#!/usr/bin/env python3
"""Two static figures for the Reissner-Nordstrom collapse companion paper.

rn_geometry.{pdf,png}  : (v,r) ingoing EF diagram with shell worldtube, horizons,
                         singularity, escaping/trapped rays, RN data card, clock.
rn_functions.{pdf,png} : 1+z vs u_ret with exponential asymptote and the wave
                         train, observables card, clock.
"""
import os, sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec, GridSpecFromSubplotSpec
from matplotlib.patches import FancyBboxPatch
from matplotlib.collections import LineCollection

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import rn_collapse_animation as anim

NAVY  = "#1B2A49"; TEAL = "#0F766E"; AMBER = "#B45309"; SLATE = "#4B5563"
SOFTB = "#EEF3F9"; SOFTA = "#FDF6E7"; SOFTT = "#E3F3F0"; RULE = "#CBD5E1"
CRIM  = "#9F1239"

FIG_W, FIG_H = 7.9, 4.45


def new_grid(left=0.025, bottom=0.04):
    fig = plt.figure(figsize=(FIG_W, FIG_H), dpi=200)
    gs = GridSpec(2, 2, width_ratios=[1.10, 1.0], height_ratios=[1.0, 0.21],
                  left=left, right=0.985, bottom=bottom, top=0.93,
                  wspace=0.10, hspace=0.18)
    return fig, gs


def bbox(alpha=0.82):
    return dict(facecolor="white", alpha=alpha, edgecolor="none", pad=1.2)


def draw_card(ax, title, lines, footer, y0=0.775, dy=0.106, fs=8.4, fsf=7.4):
    ax.set_xlim(0, 1); ax.set_ylim(0, 1); ax.axis("off")
    ax.add_patch(FancyBboxPatch((0.015, 0.02), 0.97, 0.93,
                                boxstyle="round,pad=0.012,rounding_size=0.03",
                                facecolor=SOFTA, edgecolor=AMBER, lw=0.9, zorder=1))
    ax.text(0.5, 0.90, title, fontsize=9.4, color=NAVY, fontweight="bold",
            ha="center", va="center", zorder=3)
    for k, s in enumerate(lines):
        ax.text(0.07, y0 - k * dy, s, fontsize=fs, color=NAVY, ha="left",
                va="center", zorder=3)
    ax.text(0.5, 0.055, footer, fontsize=fsf, color=SLATE, ha="center",
            va="center", zorder=3)


def draw_clock(ax, highlight=None, label=None, point=None):
    ax.set_xlim(-0.35, 3.45); ax.set_ylim(-0.70, 0.95); ax.axis("off")
    ax.annotate("", xy=(3.30, 0.0), xytext=(-0.10, 0.0),
                arrowprops=dict(arrowstyle="-|>", color=SLATE, lw=1.0))
    ticks = [(0.0, "0"), (anim.ETA_HP, r"$\eta_+$"), (anim.ETA_HM, r"$\eta_-$"),
             (np.pi, r"$\pi$")]
    for x, lab in ticks:
        ax.plot([x], [0.0], "o", color=NAVY, ms=3.4, zorder=4)
        ax.text(x, -0.24, lab, fontsize=7.7, color=NAVY, ha="center", va="top")
    for x, lab in [(0.0, "I"), (0.5*anim.ETA_HP, "II"),
                   (0.5*(anim.ETA_HP+anim.ETA_HM), "III"),
                   (0.5*(anim.ETA_HM+np.pi), "IV")]:
        ax.text(x, 0.34, lab, fontsize=7.3, color=SLATE, ha="center", va="bottom")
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


def draw_spacetime(ax, title, eta_now=None, show_labels=True):
    ax.set_xlim(0.0, anim.RMAX); ax.set_ylim(0.0, anim.VMAX)
    ax.set_xlabel(r"$r/M$", fontsize=8, labelpad=1.5)
    ax.set_ylabel(r"$v/M$   (advanced time)", fontsize=8, labelpad=1.5)
    ax.set_title(title, fontsize=9.2, color=NAVY, pad=4)
    ax.tick_params(labelsize=7.2, length=2.5, pad=1.5)
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    for s in ("left", "bottom"):
        ax.spines[s].set_color(RULE)

    vv = np.linspace(0.0, anim.V_END, 500)
    Rv = np.interp(vv, anim.V_FINE, anim.R_FINE)
    ax.fill_betweenx(vv, 0.0, Rv, color="#FDE68A", alpha=0.42, lw=0, zorder=1)
    for r, v in anim.RAYS_TRAP:
        ax.plot(r, v, color=CRIM, lw=0.95, alpha=0.85, zorder=2)
    for r, v in anim.RAYS_ESC:
        ax.plot(r, v, color=TEAL, lw=0.95, alpha=0.85, zorder=2)

    ax.plot([anim.RP, anim.RP], [0.0, anim.VMAX], color=NAVY, lw=1.35,
            ls=(0, (4.5, 2.5)), zorder=5)
    ax.plot([anim.RM, anim.RM], [0.0, anim.VMAX], color=TEAL, lw=1.05,
            ls=(0, (5.0, 2.0, 1.4, 2.0)), zorder=5)
    ax.plot([0.0, 0.0], [anim.V_END, anim.VMAX], color="#7F1D1D", lw=3.2,
            solid_capstyle="butt", zorder=6)
    ax.plot(anim.R_FINE, anim.V_FINE, color=AMBER, lw=1.1, alpha=0.35, zorder=3)
    if eta_now is None:
        eta_now = 0.0
    k = int(np.searchsorted(anim.ETA_FINE, eta_now))
    k = min(max(k, 1), len(anim.ETA_FINE))
    ax.plot(anim.R_FINE[:k], anim.V_FINE[:k], color=AMBER, lw=2.2, zorder=4,
            solid_capstyle="round")
    ax.plot([anim.R_eta(eta_now)], [anim.v_eta(eta_now)], "o", color=AMBER, ms=5.0,
            mec="white", mew=0.8, zorder=8)

    if show_labels:
        ax.text(anim.RP + 0.12, anim.VMAX - 0.55, "outer horizon\n$r_+$", color=NAVY,
                fontsize=6.8, ha="left", va="top", linespacing=1.05, zorder=7)
        ax.text(anim.RM + 0.12, 27.4, "inner horizon\n$r_-$", color=TEAL, fontsize=6.6,
                ha="left", va="top", linespacing=1.05, zorder=7)
        ax.text(0.18, anim.V_END + 0.55, "singularity", color="#7F1D1D", fontsize=6.6,
                ha="left", va="bottom", zorder=7)
        ax.text(0.985, 0.035, "teal: escaping light   crimson: trapped light",
                transform=ax.transAxes, ha="right", va="bottom", fontsize=6.2,
                color=SLATE,
                bbox=dict(facecolor="white", alpha=0.72, edgecolor="none", pad=1.0))


def figure_geometry():
    fig, gs = new_grid()
    axA = fig.add_subplot(gs[:, 0]); axB = fig.add_subplot(gs[0, 1]); axC = fig.add_subplot(gs[1, 1])
    draw_spacetime(axA, "(a) ingoing EF diagram: shell, horizons and rays", eta_now=0.0)
    draw_card(axB, "Reissner–Nordström data ($M=1$, $Q/M=0.8$)", [
        r"$f(r)=1-2M/r+Q^2/r^2$",
        r"$r_\pm=M\pm\sqrt{M^2-Q^2}=1.6M,\ 0.4M$",
        r"$\kappa=(r_+-r_-)/(2r_+^2)=0.234375/M$",
        r"$A=4\pi r_+^2=3.2\pi M^2,\quad T_H=\kappa/(2\pi)$",
        r"$\Phi_H=Q/r_+=0.5,\quad M=\kappa A/(4\pi)+\Phi_H Q$",
        r"$m=1.06061M,\quad R_0=4M$",
        r"$\eta_+=1.94791,\quad \eta_-=2.70970$",
    ], "exact charged thin shell: Minkowski interior, RN exterior")
    draw_clock(axC, highlight=None, label=None)
    fig.savefig(os.path.join(HERE, "rn_collapse_figures", "rn_geometry.pdf"))
    fig.savefig(os.path.join(HERE, "rn_collapse_figures", "rn_geometry.png"), dpi=200)
    plt.close(fig)


def figure_functions():
    fig, gs = new_grid(left=0.095, bottom=0.10)
    gsL = GridSpecFromSubplotSpec(2, 1, subplot_spec=gs[:, 0],
                                  height_ratios=[2.55, 1.0], hspace=0.55)
    axR = fig.add_subplot(gsL[0, 0]); axW = fig.add_subplot(gsL[1, 0], sharex=axR)
    axB = fig.add_subplot(gs[0, 1]); axC = fig.add_subplot(gs[1, 1])

    axR.set_xlim(0.0, anim.UMAX); axR.set_ylim(1.0, 2200.0)
    axR.set_yscale("log")
    axR.set_ylabel(r"$1+z$   (redshift of shell light)", fontsize=8, labelpad=1.5)
    axR.set_title("(b) arrival at infinity: redshift and wave train", fontsize=9.2,
                  color=NAVY, pad=4)
    axR.tick_params(labelsize=7.2, length=2.5, pad=1.5, labelbottom=False)
    for s in ("top", "right"):
        axR.spines[s].set_visible(False)
    for s in ("left", "bottom"):
        axR.spines[s].set_color(RULE)
    axR.plot(anim.U_GRID, anim.Z_GRID, color=NAVY, lw=1.45, zorder=4)
    xx = np.linspace(0.0, anim.UMAX, 200)
    axR.plot(xx, anim.C_ASYM*np.exp(anim.KAPPA*xx), color=AMBER, lw=0.95,
             ls=(0, (3.5, 2.5)), zorder=3)
    axR.text(0.975, 0.95, r"$1+z\simeq 0.0025537\,e^{\kappa u_{\rm ret}}$",
             transform=axR.transAxes, ha="right", va="top", fontsize=7.1, color=AMBER,
             bbox=bbox(0.7))
    axR.axhline(1.0, color=RULE, lw=0.6, zorder=0)
    for u, z in [(0.0, 1.3608), (20.0, float(np.interp(20.0, anim.U_GRID, anim.Z_GRID)))]:
        axR.plot([u], [z], "o", color=AMBER, ms=4.8, mec="white", mew=0.7, zorder=8)
    axR.text(3.0, 1.62, r"$u_{\rm ret}=0$", fontsize=7.0, color=AMBER)
    axR.text(8.5, 6.0, r"$\kappa=0.234375/M$", fontsize=7.0, color=SLATE)

    axW.set_xlim(0.0, anim.UMAX); axW.set_ylim(-1.15, 1.15)
    axW.set_yticks([])
    axW.tick_params(labelsize=7.2, length=2.5, pad=1.5)
    axW.set_xlabel(r"$u_{\rm ret}/M$   (retarded time at infinity)", fontsize=8, labelpad=1.5)
    for s in ("top", "right", "left"):
        axW.spines[s].set_visible(False)
    axW.spines["bottom"].set_color(RULE)
    xw = anim.U_GRID
    yw = 0.82*np.sin(anim.PHASE)
    pts = np.array([xw, yw]).T.reshape(-1, 1, 2)
    segs = np.concatenate([pts[:-1], pts[1:]], axis=1)
    lc = LineCollection(segs, cmap=anim.WAVE_CMAP, norm=plt.Normalize(0.0, 1.0), lw=1.15)
    zloc = np.exp(np.interp(0.5*(xw[:-1]+xw[1:]), anim.U_GRID, np.log(anim.Z_GRID)))
    lc.set_array(np.clip(np.log10(zloc)/3.0, 0.0, 1.0))
    axW.add_collection(lc)
    axW.text(0.992, 0.86, "wavelength stretches by $1+z$", transform=axW.transAxes,
             ha="right", va="top", fontsize=6.4, color=SLATE)

    draw_card(axB, "Observables at infinity", [
        r"$1+z=(\sqrt{f(R)+\dot R^2}+\dot R)^{-1}$",
        r"$u_{\rm ret}=\int(1+z)\,\mathrm{d}\tau$",
        r"$\kappa=0.234375/M,\quad 1/\kappa=4.2667M$",
        r"$1+z\sim C\,e^{\kappa u_{\rm ret}},\quad C=0.0025537$",
        r"$\Phi(u)=\omega_{\rm em}\tau(\eta(u)),\quad \omega_{\rm em}=4\pi/M$",
        r"$y(u)=0.82\sin\Phi(u)$",
        r"$r_{\rm ph}=(3M+\sqrt{9M^2-8Q^2})/2=2.485M$",
    ], "surface outside $r_+$: $0\\leq\\eta\\leq\\eta_+$")
    draw_clock(axC, highlight=(0.0, anim.ETA_HP), label="Phase V (here)")
    fig.savefig(os.path.join(HERE, "rn_collapse_figures", "rn_functions.pdf"))
    fig.savefig(os.path.join(HERE, "rn_collapse_figures", "rn_functions.png"), dpi=200)
    plt.close(fig)


if __name__ == "__main__":
    figure_geometry()
    figure_functions()
    print("wrote rn_geometry and rn_functions")
