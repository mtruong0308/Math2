#!/usr/bin/env python3
"""Phase II-VI figures for the Oppenheimer-Snyder collapse paper.

Same visual language as make_bh_phase1_figure.py: one physical panel on the
left, a phase-data card and the clock line eta in [0, pi] on the right.
Outputs results/bh_collapse_figures/phase{2..6}_*.{pdf,png}.
"""
import os
import sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, FancyBboxPatch
from matplotlib.gridspec import GridSpec, GridSpecFromSubplotSpec
from matplotlib.collections import LineCollection

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import black_hole_collapse_animation as anim

NAVY  = "#1B2A49"
TEAL  = "#0F766E"
AMBER = "#B45309"
SLATE = "#4B5563"
SOFTB = "#EEF3F9"
SOFTA = "#FDF6E7"
RULE  = "#CBD5E1"
CRIMSON = "#9F1239"
DARK  = "#0B1220"
LIGHT = "#E2E8F0"

STAR_CMAP = anim.STAR_CMAP
WAVE_CMAP = anim.WAVE_CMAP

OUT = os.path.join(HERE, "bh_collapse_figures")
os.makedirs(OUT, exist_ok=True)

FIG_W, FIG_H = 7.9, 4.45


def new_grid(left=0.025, bottom=0.04):
    fig = plt.figure(figsize=(FIG_W, FIG_H), dpi=200)
    gs = GridSpec(2, 2, width_ratios=[1.10, 1.0], height_ratios=[1.0, 0.21],
                  left=left, right=0.985, bottom=bottom, top=0.93,
                  wspace=0.10, hspace=0.18)
    return fig, gs


def bbox(alpha=0.82):
    return dict(facecolor="white", alpha=alpha, edgecolor="none", pad=1.2)


def draw_card(ax, title, lines, footer, y0=0.775, dy=0.106, fs=8.5, fsf=7.6):
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis("off")
    ax.add_patch(FancyBboxPatch((0.015, 0.02), 0.97, 0.93,
                                boxstyle="round,pad=0.012,rounding_size=0.03",
                                facecolor=SOFTA, edgecolor=AMBER, lw=0.9, zorder=1))
    ax.text(0.5, 0.90, title, fontsize=9.4, color=NAVY, fontweight="bold",
            ha="center", va="center", zorder=3)
    for k, s in enumerate(lines):
        ax.text(0.07, y0 - k * dy, s, fontsize=fs, color=NAVY,
                ha="left", va="center", zorder=3)
    ax.text(0.5, 0.055, footer, fontsize=fsf, color=SLATE,
            ha="center", va="center", zorder=3)


def draw_clock(ax, highlight=None, label=None, frames=False):
    ax.set_xlim(-0.65, 3.45)
    ax.set_ylim(-0.55, 0.95)
    ax.axis("off")
    ax.annotate("", xy=(3.30, 0.0), xytext=(-0.10, 0.0),
                arrowprops=dict(arrowstyle="-|>", color=SLATE, lw=1.0))
    for x, lab in [(0.0, "0"), (np.pi / 4, r"$\pi/4$"),
                   (np.pi / 2, r"$\pi/2$"), (np.pi, r"$\pi$")]:
        ax.plot([x], [0.0], "o", color=NAVY, ms=3.4, zorder=4)
        ax.text(x, -0.22, lab, fontsize=7.8, color=NAVY, ha="center", va="top")
    for x, lab in [(0.0, "I"), (np.pi / 4, "II"),
                   (np.pi / 2, "III"), (0.78 * np.pi, "IV")]:
        ax.text(x, 0.34, lab, fontsize=7.3, color=SLATE, ha="center", va="bottom")
    if frames:
        for k in range(150):
            x = np.pi * k / 149.0
            ax.plot([x, x], [-0.075, 0.075], color=SLATE, lw=0.45,
                    alpha=0.55, zorder=2)
        for k in (0, 37, 69, 92):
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
    if label:
        xc = 0.5 * (highlight[0] + highlight[1]) if highlight else np.pi / 2
        ax.text(xc, 0.62, label, fontsize=7.9, color=AMBER,
                ha="center", va="bottom")


# --------------------------------------------------------------- slice panel
def slice_canvas(ax, XL):
    YL = XL * 0.96
    ax.set_xlim(-XL, XL)
    ax.set_ylim(-YL, YL)
    ax.set_aspect("equal")
    ax.axis("off")
    ax.add_patch(Circle((0, 0), XL, facecolor=SOFTB, edgecolor="none", zorder=0))


def draw_star_disc(ax, R, dim=False, zorder=2):
    if R <= 0.03:
        return
    N = 420
    xg = np.linspace(-R, R, N)
    X, Y = np.meshgrid(xg, xg)
    RHO = np.sqrt(X * X + Y * Y)
    t = np.clip(RHO / R, 0.0, 1.0)
    rgba = STAR_CMAP(t)
    if dim:
        rgba[..., 0] *= 0.72
        rgba[..., 1] *= 0.38
        rgba[..., 2] *= 0.26
    edge = max(0.031, 0.012 * R)
    rgba[..., 3] = np.clip((R - RHO) / edge, 0.0, 1.0)
    ax.imshow(rgba, extent=(-R, R, -R, R), origin="lower", zorder=zorder,
              aspect="equal")


def clean_plot_axes(ax):
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    for s in ("left", "bottom"):
        ax.spines[s].set_color(RULE)
    ax.tick_params(labelsize=7.2, length=2.5, pad=1.5)


# ------------------------------------------------------------------ Phase II
def figure_phase2():
    fig, gs = new_grid()
    axA = fig.add_subplot(gs[:, 0])
    axB = fig.add_subplot(gs[0, 1])
    axC = fig.add_subplot(gs[1, 1])

    XL = 4.7
    slice_canvas(axA, XL)
    e = np.pi / 4
    R = float(anim.R_eta(e))
    draw_star_disc(axA, R)
    axA.add_patch(Circle((0, 0), R, fill=False, edgecolor=AMBER, lw=2.0, zorder=4))
    axA.add_patch(Circle((0, 0), 2.0, fill=False, edgecolor=NAVY, lw=1.25,
                         ls=(0, (4.5, 2.6)), zorder=5))
    axA.plot([0], [0], "o", color=NAVY, ms=5.5, zorder=6)
    axA.annotate("", xy=(R, 0), xytext=(0, 0),
                 arrowprops=dict(arrowstyle="<->", color=NAVY, lw=1.3), zorder=6)
    axA.text(1.82, 0.30, r"$R=(2+\sqrt{2})\,M$", fontsize=9.0, color=NAVY,
             ha="center", bbox=bbox(), zorder=7)
    axA.text(0.0, 4.22, "exterior: Schwarzschild (mass $M$)", fontsize=8.6,
             color=SLATE, ha="center", va="center", zorder=7)
    axA.text(0.0, -2.55, "interior: closed FLRW\ndust ball in infall", fontsize=8.4,
             color="#7C2D12", ha="center", va="center", zorder=7,
             linespacing=1.15, bbox=bbox())
    sp = (R * np.cos(np.deg2rad(43)), R * np.sin(np.deg2rad(43)))
    axA.annotate("surface\n$\\chi=\\chi_0=\\pi/4$", xy=sp, xytext=(3.55, 3.18),
                 fontsize=8.4, color=AMBER, ha="center", va="center", zorder=8,
                 linespacing=1.15, bbox=bbox(),
                 arrowprops=dict(arrowstyle="->", color=AMBER, lw=1.1))
    axA.annotate("$r=2M$", xy=(-2.0 * np.cos(np.deg2rad(18)), 2.0 * np.sin(np.deg2rad(18))),
                 xytext=(-3.35, 1.10), fontsize=8.4, color=NAVY, ha="center",
                 va="center", zorder=8, bbox=bbox(),
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=1.0))
    axA.annotate("horizon born\nat the centre", xy=(0.0, 0.0), xytext=(1.62, -1.48),
                 fontsize=8.2, color=NAVY, ha="center", va="center", zorder=8,
                 linespacing=1.15, bbox=bbox(),
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=1.0, shrinkB=4))
    axA.text(-0.98, -0.32, r"centre $\chi=0$", fontsize=7.8, color=SLATE,
             ha="center", va="center", zorder=7)
    axA.set_title("(b) comoving slice at $\\eta=\\pi/4$: horizon is born",
                  fontsize=9.2, color=NAVY, pad=4)

    draw_card(axB, "Phase II data ($\\eta=\\pi/4$)", [
        r"$\eta=\pi/4,\qquad \tau=4.221\,M$",
        r"$R=(2+\sqrt{2})\,M=3.414\,M,\ \ a=4.828\,M$",
        r"$E=1/\sqrt{2},\qquad \dot R=-0.293$",
        r"$\dot R=-\frac{1}{\sqrt{2}}\tan(\eta/2)$",
        r"$r_*=r+2M\ln|r/2M-1|,\quad v=t+r_*$",
        r"$\mathrm{d}v/\mathrm{d}\tau=1/(E-\dot R),\ \ v(\pi/4)=5.040\,M$",
        r"$u_{\rm ret}=7.597\,M,\quad 1+z=1+\sqrt{2}=2.414$",
    ], "EF chart smooth through $r=2M$; $v(0)=0$")
    draw_clock(axC, highlight=(0.0, np.pi / 4), label="Phase II (here)")
    fig.savefig(os.path.join(OUT, "phase2_infall.pdf"))
    fig.savefig(os.path.join(OUT, "phase2_infall.png"), dpi=200)
    plt.close(fig)


# ----------------------------------------------------------------- Phase III
def figure_phase3():
    fig, gs = new_grid()
    axA = fig.add_subplot(gs[:, 0])
    axB = fig.add_subplot(gs[0, 1])
    axC = fig.add_subplot(gs[1, 1])

    XL = 3.8
    slice_canvas(axA, XL)
    e = 3 * np.pi / 8
    R = float(anim.R_eta(e))
    r_h = float(anim.a_eta(e) * np.sin(e - np.pi / 4))
    draw_star_disc(axA, R)
    axA.add_patch(Circle((0, 0), R, fill=False, edgecolor=AMBER, lw=2.0, zorder=4))
    axA.add_patch(Circle((0, 0), 2.0, fill=False, edgecolor=NAVY, lw=1.05,
                         ls=(0, (4.5, 2.6)), zorder=5))
    axA.add_patch(Circle((0, 0), r_h, fill=False, edgecolor=NAVY, lw=1.7,
                         ls=(0, (3.6, 2.2)), zorder=5))
    axA.plot([0], [0], "o", color=SLATE, ms=4.2, zorder=6)
    axA.annotate("", xy=(R, 0), xytext=(0, 0),
                 arrowprops=dict(arrowstyle="<->", color=NAVY, lw=1.2), zorder=6)
    axA.text(1.55, 0.28, r"$R=2.765\,M$", fontsize=8.8, color=NAVY,
             ha="center", bbox=bbox(), zorder=7)
    axA.text(0.0, 3.48, "exterior: Schwarzschild (mass $M$)", fontsize=8.6,
             color=SLATE, ha="center", va="center", zorder=7)
    sp = (R * np.cos(np.deg2rad(48)), R * np.sin(np.deg2rad(48)))
    axA.annotate("surface\n$\\chi=\\chi_0=\\pi/4$", xy=sp, xytext=(2.62, 2.78),
                 fontsize=8.3, color=AMBER, ha="center", va="center", zorder=8,
                 linespacing=1.15, bbox=bbox(),
                 arrowprops=dict(arrowstyle="->", color=AMBER, lw=1.1))
    hp = (r_h * np.cos(np.deg2rad(140)), r_h * np.sin(np.deg2rad(140)))
    axA.annotate("horizon\n$\\chi=\\eta-\\pi/4$", xy=hp, xytext=(-2.72, 2.32),
                 fontsize=8.3, color=NAVY, ha="center", va="center", zorder=8,
                 linespacing=1.15, bbox=bbox(),
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=1.0))
    axA.annotate("$r=2M$", xy=(-2.0 * np.cos(np.deg2rad(35)),
                                -2.0 * np.sin(np.deg2rad(35))),
                 xytext=(-2.85, -1.92), fontsize=8.4, color=NAVY, ha="center",
                 va="center", zorder=8, bbox=bbox(),
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=1.0))
    ip = (1.75 * np.cos(np.deg2rad(-45)), 1.75 * np.sin(np.deg2rad(-45)))
    axA.annotate("interior: closed FLRW\ndust ball", xy=ip, xytext=(1.98, -3.05),
                 fontsize=8.3, color="#7C2D12", ha="center", va="center",
                 zorder=8, linespacing=1.15, bbox=bbox(),
                 arrowprops=dict(arrowstyle="->", color="#7C2D12", lw=1.0))
    axA.text(0.0, -0.30, r"centre $\chi=0$", fontsize=7.8, color=SLATE,
             ha="center", va="top", zorder=7)
    axA.set_title("(c) comoving slice at $\\eta=3\\pi/8$: horizon sweeps outward",
                  fontsize=9.2, color=NAVY, pad=4)

    draw_card(axB, "Phase III data ($\\eta=3\\pi/8$)", [
        r"$\eta=3\pi/8,\qquad \tau=5.945\,M$",
        r"$R=2.765\,M,\qquad a=3.911\,M$",
        r"$\chi=\eta-\pi/4,\qquad r_h=a\,\sin(\eta-\pi/4)$",
        r"$r_h(3\pi/8)=1.497\,M$",
        r"$v_h(\eta)=v_s(2\eta-\pi/2)$",
        r"$v(\pi/2)=2\ln 2+2\pi=7.669\,M$",
        r"at $\eta=\pi/2$: $R=2M$, $\dot R=-1/\sqrt{2}$",
    ], "horizon born at $\\eta=\\pi/4$; meets surface at $\\eta=\\pi/2$")
    draw_clock(axC, highlight=(np.pi / 4, np.pi / 2), label="Phase III (here)")
    fig.savefig(os.path.join(OUT, "phase3_horizon_sweep.pdf"))
    fig.savefig(os.path.join(OUT, "phase3_horizon_sweep.png"), dpi=200)
    plt.close(fig)


# ------------------------------------------------------------------ Phase IV
def figure_phase4():
    fig, gs = new_grid()
    axA = fig.add_subplot(gs[:, 0])
    axB = fig.add_subplot(gs[0, 1])
    axC = fig.add_subplot(gs[1, 1])

    XL = 3.5
    slice_canvas(axA, XL)
    e = 3 * np.pi / 4
    R = float(anim.R_eta(e))
    # horizon / black-hole shadow disc r < 2M
    axA.add_patch(Circle((0, 0), 2.0, facecolor=DARK, edgecolor="none",
                         alpha=0.96, zorder=1))
    axA.add_patch(Circle((0, 0), 2.0, fill=False, edgecolor=LIGHT, lw=1.2,
                         ls=(0, (4.5, 2.6)), zorder=5))
    # the star, now a small dim ember inside the horizon
    draw_star_disc(axA, R, dim=True, zorder=3)
    axA.add_patch(Circle((0, 0), R, fill=False, edgecolor=AMBER, lw=1.6, zorder=4))
    axA.text(0.0, 3.18, "exterior: Schwarzschild (mass $M$)", fontsize=8.6,
             color=SLATE, ha="center", va="center", zorder=7)
    hp = (2.0 * np.cos(np.deg2rad(138)), 2.0 * np.sin(np.deg2rad(138)))
    axA.annotate("horizon\n$r=2M$", xy=hp, xytext=(-2.62, 1.86),
                 fontsize=8.3, color=NAVY, ha="center", va="center", zorder=8,
                 linespacing=1.15, bbox=bbox(),
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=1.0))
    sp = (R * np.cos(np.deg2rad(48)), R * np.sin(np.deg2rad(48)))
    axA.annotate("star: $R=(2-\\sqrt{2})\\,M$\n$=0.586\\,M$,  surface $\\chi=\\chi_0$",
                 xy=sp, xytext=(1.95, 1.72), fontsize=8.2, color=AMBER,
                 ha="center", va="center", zorder=8, linespacing=1.15, bbox=bbox(),
                 arrowprops=dict(arrowstyle="->", color=AMBER, lw=1.1))
    axA.text(0.0, -0.72, r"centre $\chi=0$", fontsize=7.7, color=LIGHT,
             ha="center", va="top", zorder=7)
    axA.text(0.0, -1.42, "singularity forms\nat $\\eta=\\pi$", fontsize=7.7,
             color=LIGHT, ha="center", va="center", linespacing=1.15, zorder=7)
    axA.set_title("(d) comoving slice at $\\eta=3\\pi/4$: star inside the horizon",
                  fontsize=9.2, color=NAVY, pad=4)

    draw_card(axB, "Phase IV data ($\\eta=3\\pi/4$)", [
        r"$\eta=3\pi/4,\qquad \tau=8.664\,M$",
        r"$R=(2-\sqrt{2})\,M=0.586\,M$",
        r"$\dot R=-1.707$",
        r"singularity: $r=0,\ \ v\in[8.494,\ 8.566]\,M$",
        r"$v(3\pi/4)=8.494\,M$ (centre), $v(\pi)=8.566\,M$",
        r"worldtube: $0\leq v\leq v(\pi)$, $0\leq r\leq R(\eta(v))$",
        r"$\tau(\pi)=2\sqrt{2}\,\pi M=8.886\,M$",
    ], "for $\\eta\\geq\\pi/2$ no signal escapes to infinity")
    draw_clock(axC, highlight=(np.pi / 2, np.pi), label="Phase IV (here)")
    fig.savefig(os.path.join(OUT, "phase4_inside_horizon.pdf"))
    fig.savefig(os.path.join(OUT, "phase4_inside_horizon.png"), dpi=200)
    plt.close(fig)


# ------------------------------------------------------------------- Phase V
def figure_phase5():
    fig, gs = new_grid(left=0.095, bottom=0.095)
    gsL = GridSpecFromSubplotSpec(2, 1, subplot_spec=gs[:, 0],
                                  height_ratios=[2.55, 1.0], hspace=0.55)
    axR = fig.add_subplot(gsL[0, 0])
    axF = fig.add_subplot(gsL[1, 0], sharex=axR)
    axB = fig.add_subplot(gs[0, 1])
    axC = fig.add_subplot(gs[1, 1])

    UMAX = 40.0
    # redshift curve
    axR.set_xlim(0, UMAX)
    axR.set_ylim(1.0, 2200.0)
    axR.set_yscale("log")
    clean_plot_axes(axR)
    axR.set_ylabel(r"$1+z$   (redshift)", fontsize=8, labelpad=1.5)
    axR.set_title("(e) image at infinity: exponential redshift and flux",
                  fontsize=9.2, color=NAVY, pad=4)
    axR.tick_params(labelbottom=False)
    axR.plot(anim.UC, anim.ZC, color=NAVY, lw=1.5, zorder=4)
    xx = np.linspace(0.0, UMAX, 200)
    axR.plot(xx, np.exp(anim.CINF + xx / 4.0), color=AMBER, lw=0.95,
             ls=(0, (3.5, 2.5)), zorder=3)
    axR.text(0.025, 0.95, r"$1+z\sim e^{-1-\pi/2}\,e^{\,u/(4M)}$ (dashed)",
             transform=axR.transAxes, ha="left", va="top", fontsize=7.4,
             color=AMBER, bbox=bbox(0.7))
    axR.axhline(1.0, color=RULE, lw=0.6, zorder=0)
    # markers at eta = 0 and pi/4
    for e, txt, tx, ty in [(0.0, r"$\eta=0$", 1.0, 1.95),
                           (np.pi / 4, r"$\eta=\pi/4$", 9.0, 4.40)]:
        uu, zz = float(anim.u_ret(e)), float(anim.one_plus_z(e))
        axR.plot([uu], [zz], "o", color=AMBER, ms=5.0, mec="white", mew=0.7, zorder=8)
        axR.text(tx, ty, txt, fontsize=7.3, color=AMBER, ha="left", va="center")
    # flux curve
    axF.set_yscale("log")
    axF.set_ylim(5e-8, 1.5)
    clean_plot_axes(axF)
    axF.set_ylabel(r"$\mathcal{F}/\mathcal{F}_0$", fontsize=8, labelpad=2)
    axF.set_xlabel(r"$u/M$   (retarded time at infinity)", fontsize=8, labelpad=1.5)
    axF.plot(anim.UC, anim.ZC ** -2.0, color=TEAL, lw=1.4, zorder=4)
    axF.text(19.0, 3.0e-2, r"$\mathcal{F}/\mathcal{F}_0=(1+z)^{-2}$",
             color=TEAL, fontsize=7.4)
    for e in (0.0, np.pi / 4):
        uu, zz = float(anim.u_ret(e)), float(anim.one_plus_z(e))
        axF.plot([uu], [zz ** -2], "o", color=AMBER, ms=4.4, mec="white", mew=0.6, zorder=8)

    draw_card(axB, "Phase V: quantities at infinity", [
        r"$u_{\rm ret}(\eta)=v-2R-4M\ln|R/2M-1|+8M$",
        r"$1+z=\mathrm{d}u/\mathrm{d}\tau=\sqrt{2}/[1-\tan(\eta/2)]$",
        r"$1+z\sim e^{-1-\pi/2}\,e^{\,u/(4M)}$",
        r"$e^{-1-\pi/2}=0.07647,\qquad 4M=1/\kappa$",
        r"$\mathcal{F}/\mathcal{F}_0=(1+z)^{-2}$",
        r"$\eta=0$: $1+z=\sqrt{2}$;  $\eta=\pi/4$: $1+z=1+\sqrt{2}$",
        r"$\eta\to\pi/2^-$: $u_{\rm ret}\to\infty,\ 1+z\to\infty$",
    ], "the surface freezes at $r=2M$ for the distant observer")
    draw_clock(axC, highlight=(0.0, np.pi / 2), label="Phase V (here)")
    fig.savefig(os.path.join(OUT, "phase5_redshift_flux.pdf"))
    fig.savefig(os.path.join(OUT, "phase5_redshift_flux.png"), dpi=200)
    plt.close(fig)


# ------------------------------------------------------------------ Phase VI
def figure_phase6():
    fig, gs = new_grid(left=0.095, bottom=0.095)
    gsL = GridSpecFromSubplotSpec(2, 1, subplot_spec=gs[:, 0],
                                  height_ratios=[1.0, 1.38], hspace=0.55)
    axW = fig.add_subplot(gsL[0, 0])
    axT = fig.add_subplot(gsL[1, 0])
    axB = fig.add_subplot(gs[0, 1])
    axC = fig.add_subplot(gs[1, 1])

    UMAX = 40.0
    # wave train, coloured by local redshift
    axW.set_xlim(0.0, UMAX)
    axW.set_ylim(-1.15, 1.15)
    clean_plot_axes(axW)
    axW.set_yticks([])
    axW.set_ylabel("wave train", fontsize=8, labelpad=4)
    axW.set_xlabel(r"$u/M$", fontsize=8, labelpad=1.5)
    axW.set_title("(f) frame sampling and the stretched wave train",
                  fontsize=9.2, color=NAVY, pad=4)
    axW.tick_params(labelbottom=False)
    xw = anim.U_GRID
    yw = 0.82 * np.sin(anim.PHASE)
    pts = np.array([xw, yw]).T.reshape(-1, 1, 2)
    segs = np.concatenate([pts[:-1], pts[1:]], axis=1)
    lc = LineCollection(segs, cmap=WAVE_CMAP, norm=plt.Normalize(0.0, 1.0), lw=1.15)
    zloc = np.exp(np.interp(0.5 * (xw[:-1] + xw[1:]), anim.UC, np.log(anim.ZC)))
    lc.set_array(np.clip(np.log10(zloc) / 3.0, 0.0, 1.0))
    axW.add_collection(lc)
    axW.text(0.992, 0.88, "wavelength $\\propto 1+z$ stretches",
             transform=axW.transAxes, ha="right", va="top", fontsize=6.6,
             color=SLATE)

    # tau(eta) with the 150 frame samples and the four poster frames
    axT.set_xlim(0.0, np.pi)
    axT.set_ylim(0.0, 9.4)
    clean_plot_axes(axT)
    ee = np.linspace(0.0, np.pi, 800)
    axT.plot(ee, anim.tau_eta(ee), color=SLATE, lw=1.1, zorder=3)
    ks = np.arange(150)
    etas = np.pi * ks / 149.0
    axT.plot(etas, anim.tau_eta(etas), "o", color=NAVY, ms=1.5, zorder=4)
    for k, tx, ty in [(0, 0.30, 0.45), (37, 1.08, 3.55), (69, 1.75, 6.15),
                      (92, 2.24, 7.35)]:
        e = np.pi * k / 149.0
        axT.plot([e], [anim.tau_eta(e)], "o", color=AMBER, ms=5.0,
                 mec="white", mew=0.7, zorder=6)
        axT.text(tx, ty, f"$k={k}$", fontsize=7.0, color=AMBER, ha="left", va="center")
    axT.set_xticks([0.0, np.pi / 4, np.pi / 2, np.pi])
    axT.set_xticklabels(["0", r"$\pi/4$", r"$\pi/2$", r"$\pi$"])
    axT.set_yticks([0, 2, 4, 6, 8])
    axT.set_xlabel(r"$\eta$", fontsize=8, labelpad=1.5)
    axT.set_ylabel(r"$\tau/M$", fontsize=8, labelpad=2)
    axT.text(0.035, 0.93, r"$N=150$,  $\Delta\eta=\pi/149$",
             transform=axT.transAxes, ha="left", va="top", fontsize=7.3,
             color=NAVY, bbox=bbox(0.75))

    draw_card(axB, "Phase VI: frame sampling", [
        r"$\eta_k=\pi k/(N-1),\quad k=0,1,\dots,N-1$",
        r"$N=150,\qquad \Delta\eta=\pi/149=0.0211$",
        r"GIF 25 fps (40 ms/frame); MP4 25 fps, 6 s",
        r"poster frames $k=0,37,69,92$",
        r"$\Phi(u)=\omega_{\rm em}\,\tau(\eta(u)),\quad \omega_{\rm em}=4\pi/M$",
        r"$y(u)=0.82\,\sin\Phi(u)$",
        r"$\mathrm{d}\Phi/\mathrm{d}u=\omega_{\rm em}/(1+z)$",
    ], "each frame evaluates eqs. (1)–(27) at $\\eta=\\eta_k$")
    draw_clock(axC, highlight=None, label="Phase VI (here)", frames=True)
    fig.savefig(os.path.join(OUT, "phase6_frame_sampling.pdf"))
    fig.savefig(os.path.join(OUT, "phase6_frame_sampling.png"), dpi=200)
    plt.close(fig)


if __name__ == "__main__":
    figure_phase2()
    figure_phase3()
    figure_phase4()
    figure_phase5()
    figure_phase6()
    for name in ("phase2_infall", "phase3_horizon_sweep", "phase4_inside_horizon",
                 "phase5_redshift_flux", "phase6_frame_sampling"):
        print("wrote", os.path.join(OUT, name + ".pdf"), "and .png")
