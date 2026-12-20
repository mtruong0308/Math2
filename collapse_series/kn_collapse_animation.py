#!/usr/bin/env python3
"""
Collapse of a rotating charged star into a Kerr-Newman black hole.

Units G = c = 1, M = 1, a/M = 0.6, Q/M = 0.6 (subextremal: a^2 + Q^2 = 0.72 < 1).

EXACT Kerr-Newman exterior (Boyer-Lindquist / Kerr-Schild form):
  Sigma = r^2 + a^2 cos^2(theta),  Delta = r^2 - 2 M r + a^2 + Q^2,
  Acal  = (r^2 + a^2)^2 - a^2 Delta sin^2(theta),
  horizons      r_pm = M +- sqrt(M^2 - a^2 - Q^2) = 1.52915 M, 0.47085 M,
  ergosphere    r_E(theta) = M + sqrt(M^2 - Q^2 - a^2 cos^2(theta)),  r_E(pi/2) = 1.8 M,
  Omega_H       = a / (r_+^2 + a^2) = 0.222362 / M,
  kappa         = sqrt(M^2 - a^2 - Q^2) / (r_+^2 + a^2) = 0.196105 / M,
  Phi_H         = Q r_+ / (r_+^2 + a^2) = 0.34003,
  area          A = 4 pi (r_+^2 + a^2) = 33.9078 M^2,
  frame dragging omega = -g_{t phi}/g_{phi phi} = a (2 M r - Q^2) / Acal,
  ZAMO lapse     alpha = sqrt(Sigma Delta / Acal).
  Kerr-Schild oblate coordinates rho = sqrt(r^2+a^2) sin(theta), z = r cos(theta);
  the ring singularity r = 0, theta = pi/2 is the circle rho = a = 0.6 M.

COLLAPSE MODEL (not a solution of the rotating charged Einstein-Maxwell equations):
  the star surface is the homologous family of oblate spheroids r = R(eta) with
      R(eta) = R0 cos^2(eta/2),   R0 = 4 M,   0 <= eta <= pi,
  equatorial Kerr-Schild radius rho_s(eta) = sqrt(R(eta)^2 + a^2), polar radius R.
  It crosses the equatorial ergosphere (R = 1.8 M) at eta = 1.67096, the outer
  horizon (R = r_+ = 1.52915 M) at eta = 1.80845, the inner horizon
  (R = r_- = 0.47085 M) at eta = 2.44118, and flattens onto the disk r = 0
  bounded by the ring rho = a at eta = pi.  No closed-form rotating charged
  collapse matched to Kerr-Newman is known; every Kerr-Newman quantity drawn
  (horizons, ergosphere, frame dragging, ZAMO lapse, ring) is exact.

Panels:
  A  meridional Kerr-Schild section (rho, z): star, ergosphere, outer and inner
     horizons, ring points, spin axis.
  B  equatorial slice: rotating charged star disc, horizon/ergosphere/ring
     circles, surface charges, electric-field arrows, photon wavelets,
     frame-dragging arrows.
  C  equatorial Kerr-Newman functions vs r/M: ZAMO redshift 1/alpha and frame
     dragging omega/Omega_H with a marker at the star surface R(eta).
"""
import os, sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec, GridSpecFromSubplotSpec
from matplotlib.patches import Circle, Ellipse
from matplotlib.colors import LinearSegmentedColormap
from matplotlib.collections import LineCollection

# ----------------------------------------------------------------- palette
NAVY     = "#1B2A49"
TEAL     = "#0F766E"
AMBER    = "#B45309"
SLATE    = "#4B5563"
SOFTBLUE = "#EEF3F9"
SOFTTEAL = "#E3F3F0"
SOFTAMBER= "#FDF6E7"
RULE     = "#CBD5E1"
CRIMSON  = "#9F1239"

STAR_CMAP = LinearSegmentedColormap.from_list(
    "star", ["#FFFDE7", "#FEF08A", "#FBBF24", "#F97316", "#B45309", "#7C2D12"])
WAVE_CMAP = LinearSegmentedColormap.from_list(
    "wave", ["#38BDF8", "#FDE047", "#FB923C", "#B91C1C"])

# ----------------------------------------------------------------- physics (M = 1)
M       = 1.0
A_SPIN  = 0.6
Q       = 0.6
CHI     = A_SPIN / M
DISC    = M*M - A_SPIN*A_SPIN - Q*Q            # 0.28
RP      = M + np.sqrt(DISC)                    # 1.529150
RM      = M - np.sqrt(DISC)                    # 0.470850
OM_H    = A_SPIN / (RP*RP + A_SPIN*A_SPIN)
KAPPA   = np.sqrt(DISC) / (RP*RP + A_SPIN*A_SPIN)
AREA    = 4.0 * np.pi * (RP*RP + A_SPIN*A_SPIN)
PHI_H   = Q * RP / (RP*RP + A_SPIN*A_SPIN)
R0      = 4.0 * M
RHO_H   = np.sqrt(RP*RP + A_SPIN*A_SPIN)
RHO_M   = np.sqrt(RM*RM + A_SPIN*A_SPIN)
R_E_EQ  = M + np.sqrt(M*M - Q*Q)
RHO_E   = np.sqrt(R_E_EQ**2 + A_SPIN*A_SPIN)
ETA_E   = 2.0 * np.arccos(np.sqrt(R_E_EQ / R0))
ETA_HP  = 2.0 * np.arccos(np.sqrt(RP / R0))
ETA_HM  = 2.0 * np.arccos(np.sqrt(RM / R0))

def R_eta(e):
    return R0 * np.cos(0.5 * e)**2

def rho_s(e):
    return np.sqrt(R_eta(e)**2 + A_SPIN**2)

def r_E(theta):
    return M + np.sqrt(np.maximum(M*M - Q*Q - A_SPIN*A_SPIN*np.cos(theta)**2, 0.0))

def omega_eq(r):
    D = r*r - 2.0*M*r + A_SPIN*A_SPIN + Q*Q
    Ae = (r*r + A_SPIN*A_SPIN)**2 - A_SPIN*A_SPIN*D
    return A_SPIN * (2.0*M*r - Q*Q) / Ae

def alpha_eq(r):
    D = r*r - 2.0*M*r + A_SPIN*A_SPIN + Q*Q
    Ae = (r*r + A_SPIN*A_SPIN)**2 - A_SPIN*A_SPIN*D
    return np.sqrt(np.maximum(r*r * D / Ae, 0.0))

# precomputed curves
_TH = np.linspace(0.0, np.pi, 260)
_RE = r_E(_TH)
_RHO_E = np.sqrt(_RE**2 + A_SPIN**2) * np.sin(_TH)
_Z_E   = _RE * np.cos(_TH)
_RHO_H = RHO_H * np.sin(_TH)
_Z_H   = RP * np.cos(_TH)

R_GRID = RP + np.geomspace(1e-5, 6.0 - RP, 700)
Z_GRID = 1.0 / alpha_eq(R_GRID)
W_GRID = omega_eq(R_GRID) / OM_H
W_MASK = Z_GRID <= 1000.0

_N = 320
_g = np.linspace(-1.0, 1.0, _N)
_Xg, _Yg = np.meshgrid(_g, _g)
_QG = np.sqrt(_Xg*_Xg + _Yg*_Yg)


def star_rgba(q, rel_edge, dim=False):
    rgba = STAR_CMAP(np.clip(q, 0.0, 1.0))
    if dim:
        rgba[..., 0] *= 0.72
        rgba[..., 1] *= 0.38
        rgba[..., 2] *= 0.26
    rgba[..., 3] = np.clip((1.0 - q) / rel_edge, 0.0, 1.0)
    return rgba


def curved_arrow(ax, rad, th0, dth, color, lw=1.1, alpha=0.8, ms=8):
    th = np.linspace(th0, th0 + dth, 30)
    x, y = rad*np.cos(th), rad*np.sin(th)
    ax.plot(x, y, color=color, lw=lw, alpha=alpha, zorder=6, solid_capstyle="round")
    ax.annotate("", xy=(x[-1], y[-1]), xytext=(x[-3], y[-3]),
                arrowprops=dict(arrowstyle="-|>", color=color, lw=lw, alpha=alpha,
                                mutation_scale=ms), zorder=7)


# ------------------------------------------------------------------ Panel A
def draw_panel_A(ax, eta_now):
    R = float(R_eta(eta_now))
    rs = float(np.sqrt(R*R + A_SPIN*A_SPIN))
    inside = R < RP
    ax.set_xlim(-4.85, 4.85); ax.set_ylim(-4.66, 4.66)
    ax.set_aspect("equal"); ax.axis("off")
    ax.set_title("meridional slice (Kerr–Schild)", fontsize=8.2, color=NAVY, pad=4)

    ax.plot([0.0, 0.0], [-4.5, 4.3], color=SLATE, lw=0.6, alpha=0.28, zorder=0)
    for sgn in (1.0, -1.0):
        ax.fill(np.concatenate([sgn*_RHO_E, sgn*_RHO_H[::-1]]),
                np.concatenate([_Z_E, _Z_H[::-1]]), color=SOFTTEAL, lw=0, zorder=1)

    # black-hole interior r < r_+ and inner horizon r = r_-
    ax.add_patch(Ellipse((0.0, 0.0), 2.0*RHO_H, 2.0*RP, facecolor="#0B1220",
                         edgecolor="none", alpha=0.95, zorder=2))
    ax.add_patch(Ellipse((0.0, 0.0), 2.0*RHO_M, 2.0*RM, fill=False, edgecolor=TEAL,
                         lw=1.05, ls=(0, (2.2, 1.8)), zorder=2.5))

    if R > 0.03:
        rel_edge = max(0.035, 0.03 + 0.02/max(rs, 0.2))
        rgba = star_rgba(_QG, rel_edge, dim=inside)
        ax.imshow(rgba, extent=(-rs, rs, -R, R), origin="lower",
                  interpolation="bilinear", zorder=3, aspect="equal")
        ax.add_patch(Ellipse((0.0, 0.0), 2.0*rs, 2.0*R, fill=False,
                             edgecolor=AMBER, lw=1.8, zorder=4))
    else:
        ax.plot([-A_SPIN, A_SPIN], [0.0, 0.0], color=AMBER, lw=2.2,
                solid_capstyle="round", zorder=4)

    ax.plot([-A_SPIN, A_SPIN], [0.0, 0.0], "o", color="#7F1D1D", ms=4.6,
            mec="white", mew=0.6, zorder=5)
    ax.add_patch(Ellipse((0.0, 0.0), 2.0*RHO_H, 2.0*RP, fill=False,
                         edgecolor=NAVY, lw=1.35, ls=(0, (4.5, 2.5)), zorder=6))
    for sgn in (1.0, -1.0):
        ax.plot(sgn*_RHO_E, _Z_E, color=TEAL, lw=1.05, ls=(0, (5.0, 2.0, 1.4, 2.0)),
                zorder=6)

    bb = dict(facecolor="white", alpha=0.78, edgecolor="none", pad=0.8)
    ax.annotate("horizon $r_+$", xy=(RHO_H*np.sin(np.pi/4), RP*np.cos(np.pi/4)),
                xytext=(2.45, 2.55), fontsize=6.8, color=NAVY, ha="left",
                va="center", zorder=8, bbox=bb,
                arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.9))
    ax.annotate("ergosphere $r_E(\\theta)$", xy=(-_RHO_E[195], _Z_E[195]),
                xytext=(-4.65, -2.75), fontsize=6.8, color=TEAL, ha="left",
                va="center", zorder=8, bbox=bb,
                arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.9))
    ax.annotate("ring singularity", xy=(A_SPIN, 0.0),
                xytext=(2.15, -1.05), fontsize=6.8, color="#7F1D1D",
                ha="left", va="center", zorder=8, bbox=bb,
                arrowprops=dict(arrowstyle="->", color="#7F1D1D", lw=0.9, shrinkB=3))
    ax.annotate("inner horizon $r_-$", xy=(-RHO_M*0.707, RM*0.707),
                xytext=(-4.65, 1.25), fontsize=6.6, color=TEAL, ha="left",
                va="center", zorder=8, bbox=bb,
                arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.8))
    ax.annotate("star surface $R(\\eta)$",
                xy=(-rs*np.sin(np.pi/4), R*np.cos(np.pi/4)),
                xytext=(-4.65, 3.05), fontsize=6.8, color=AMBER, ha="left",
                va="center", zorder=8, bbox=bb,
                arrowprops=dict(arrowstyle="->", color=AMBER, lw=0.9))
    ax.text(-4.65, 4.58, f"$R/M = {R:.2f}$", fontsize=7.3, color=NAVY, va="top", zorder=8)
    ax.text(-4.65, 4.14, f"$a/M = {CHI:.2f},\\ Q/M = {Q:.2f}$", fontsize=7.0,
            color=SLATE, va="top", zorder=8)
    ax.text(0.14, 4.58, "spin axis", fontsize=6.2, color=SLATE, ha="left", va="top", zorder=8)


# ------------------------------------------------------------------ Panel B
def draw_panel_B(ax, eta_now):
    R = float(R_eta(eta_now))
    rs = float(rho_s(eta_now))
    inside = R < RP
    ax.set_xlim(-5.0, 5.0); ax.set_ylim(-5.0, 5.0)
    ax.set_aspect("equal"); ax.axis("off")
    ax.set_title("equatorial slice: the star shrinks and spins", fontsize=8.2,
                 color=NAVY, pad=4)

    ax.add_patch(Circle((0.0, 0.0), RHO_E, facecolor=SOFTTEAL, edgecolor="none", zorder=0.6))
    ax.add_patch(Circle((0.0, 0.0), RHO_H, facecolor="#0B1220", edgecolor="none",
                        alpha=0.95, zorder=1))

    if rs > 0.05:
        rel_edge = max(0.035, 0.035/rs + 0.03)
        rgba = star_rgba(_QG, rel_edge, dim=inside)
        ax.imshow(rgba, extent=(-rs, rs, -rs, rs), origin="lower",
                  interpolation="bilinear", zorder=2, aspect="equal")
        phi_rot = 2.0 * eta_now
        for k in range(6):
            frac = np.linspace(0.22, 0.90, 70)
            rr = frac * rs
            ang = phi_rot + k*2.0*np.pi/6.0 + 1.15*frac**1.25
            ax.plot(rr*np.cos(ang), rr*np.sin(ang), color="white", lw=1.0,
                    alpha=0.52 if not inside else 0.32, zorder=4.2,
                    solid_capstyle="round")

    # charge markers + electric-field arrows
    if rs > 0.12:
        for j in range(12):
            th = 2.0*np.pi*j/12.0 + 0.13
            ax.text((R + 0.10)*np.cos(th), (R + 0.10)*np.sin(th), "+",
                    color=AMBER, fontsize=6.2, ha="center", va="center", zorder=5.5)
    if (not inside) and R > 0.15:
        L = min(0.85, 0.22 + 0.9*Q/(R*R))
        for j in range(8):
            th = 2.0*np.pi*j/8.0 + 0.35
            r0 = R + 0.24
            r1 = r0 + L
            ax.annotate("", xy=(r1*np.cos(th), r1*np.sin(th)),
                        xytext=(r0*np.cos(th), r0*np.sin(th)),
                        arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.95,
                                        alpha=0.85), zorder=4.5)

    # photon wavelets
    if (not inside) and rs > 0.2:
        zf = float(1.0 / max(float(alpha_eq(max(R, RP + 1e-6))), 1e-6))
        col = WAVE_CMAP(np.clip(np.log10(max(zf, 1.0))/2.2, 0.0, 1.0))
        s = np.linspace(0.0, 1.0, 55)
        for th in np.linspace(0.0, 2.0*np.pi, 8)[:-1] + 0.30:
            rr = rs + 0.16 + 0.55*s
            ang = th + 0.10*np.sin(2.0*np.pi*2.3*s)*(1.0/(0.7 + 0.35*rr))
            ax.plot(rr*np.cos(ang), rr*np.sin(ang), color=col, lw=1.0, alpha=0.9,
                    zorder=4.5, solid_capstyle="round")

    # ring, horizon and ergosphere circles
    ax.add_patch(Circle((0.0, 0.0), A_SPIN, fill=False, edgecolor="white", lw=2.6,
                        ls=(0, (2.2, 1.6)), zorder=5.15))
    ax.add_patch(Circle((0.0, 0.0), A_SPIN, fill=False, edgecolor="#7F1D1D", lw=1.2,
                        ls=(0, (2.2, 1.6)), zorder=5.25))
    ax.add_patch(Circle((0.0, 0.0), RHO_H, fill=False, edgecolor=NAVY, lw=1.3,
                        ls=(0, (4.0, 2.4)), zorder=5))
    ax.add_patch(Circle((0.0, 0.0), RHO_M, fill=False, edgecolor=TEAL, lw=1.0,
                        ls=(0, (2.2, 1.8)), zorder=5))
    ax.add_patch(Circle((0.0, 0.0), RHO_E, fill=False, edgecolor=TEAL, lw=1.05,
                        ls=(0, (5.0, 2.0, 1.4, 2.0)), zorder=5))

    curved_arrow(ax, 4.70, np.deg2rad(55.0), np.deg2rad(28.0), NAVY, lw=1.0, alpha=0.65)
    curved_arrow(ax, 4.70, np.deg2rad(235.0), np.deg2rad(28.0), NAVY, lw=1.0, alpha=0.65)
    ax.text(4.86, -0.10, "frame dragging", fontsize=6.2, color=NAVY, ha="center",
            va="center", rotation=90, zorder=8)

    bb = dict(facecolor="white", alpha=0.78, edgecolor="none", pad=0.8)
    ax.annotate("outer horizon $r_+$", xy=(RHO_H*np.cos(-0.72), RHO_H*np.sin(-0.72)),
                xytext=(2.85, -2.95), fontsize=6.8, color=NAVY, ha="left",
                va="center", zorder=8, bbox=bb,
                arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.9))
    ax.annotate("ergosphere $r_E(\\pi/2)$", xy=(RHO_E*np.cos(0.64), RHO_E*np.sin(0.64)),
                xytext=(2.25, 3.05), fontsize=6.8, color=TEAL, ha="left",
                va="center", zorder=8, bbox=bb,
                arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.9))
    ax.annotate("ring $\\rho=a$", xy=(A_SPIN*np.cos(-2.25), A_SPIN*np.sin(-2.25)),
                xytext=(-4.65, -3.35), fontsize=6.8, color="#7F1D1D", ha="left",
                va="center", zorder=8, bbox=bb,
                arrowprops=dict(arrowstyle="->", color="#7F1D1D", lw=0.9, shrinkB=3))

    ax.text(-4.75, 4.68, f"$R/M = {R:.2f}$", fontsize=7.3, color=NAVY, va="top", zorder=8)
    ax.text(-4.75, 4.24, f"$\\rho_s/M = {rs:.2f}$", fontsize=7.3, color=SLATE, va="top", zorder=8)
    ax.text(-4.75, -4.55, f"$Q/M = {Q:.2f}$", fontsize=7.3, color=TEAL, va="bottom", zorder=8)
    if R > RP:
        zf = 1.0 / float(alpha_eq(R))
        ax.text(4.65, -4.55, f"$1/\\alpha = {zf:.2f}$", fontsize=7.3, color=AMBER,
                va="bottom", ha="right", zorder=8)
    else:
        ax.text(4.65, -4.55, "no signal escapes", fontsize=7.3, color=CRIMSON,
                va="bottom", ha="right", zorder=8)


# ------------------------------------------------------------------ Panel C
def draw_panel_C(axR, axW, eta_now):
    R = float(R_eta(eta_now))
    inside = R < RP
    for ax in (axR, axW):
        ax.set_xlim(1.42, 6.0)
        for s in ("top", "right"):
            ax.spines[s].set_visible(False)
        for s in ("left", "bottom"):
            ax.spines[s].set_color(RULE)
        ax.tick_params(labelsize=7, length=2.5, pad=1.5)
        ax.axvspan(1.42, RP, color="#E2E8F0", alpha=0.55, lw=0, zorder=0)
        ax.axvline(RP, color=NAVY, lw=1.1, ls=(0, (4.0, 2.4)), zorder=2)
        ax.axvline(R_E_EQ, color=TEAL, lw=0.95, ls=(0, (5.0, 2.0, 1.4, 2.0)), zorder=2)

    axR.set_yscale("log"); axR.set_ylim(1.0, 1000.0)
    axR.set_ylabel("$1/\\alpha$   (ZAMO redshift, equator)", fontsize=8, labelpad=2)
    axR.set_title("Kerr–Newman functions along the equator", fontsize=8.2, color=NAVY, pad=4)
    axR.tick_params(labelbottom=False)
    axR.plot(R_GRID[W_MASK], Z_GRID[W_MASK], color=NAVY, lw=1.45, zorder=4)
    axR.axhline(1.0, color=RULE, lw=0.6, zorder=0)
    if (R > RP) and (R <= 6.0):
        zf = 1.0 / float(alpha_eq(R))
        axR.plot([R], [zf], "o", color=AMBER, ms=5.2, mec="white", mew=0.8, zorder=8)
        axR.axvline(R, color=AMBER, lw=0.8, ls=":", zorder=1)
        axR.text(0.035, 0.95, f"$1/\\alpha = {zf:.2f}$", transform=axR.transAxes,
                 va="top", ha="left", fontsize=7.2, color=NAVY,
                 bbox=dict(facecolor="white", alpha=0.72, edgecolor="none", pad=1.0))
    else:
        axR.text(0.035, 0.95, "surface is inside the outer horizon:\nno outgoing signal reaches infinity",
                 transform=axR.transAxes, va="top", ha="left", fontsize=7.0,
                 color=CRIMSON, linespacing=1.25)

    axW.set_ylim(0.0, 1.06)
    axW.set_ylabel("$\\omega/\\Omega_H$", fontsize=8, labelpad=2)
    axW.set_xlabel("$r/M$   (equatorial Boyer–Lindquist radius)", fontsize=8, labelpad=1.5)
    axW.plot(R_GRID, W_GRID, color=TEAL, lw=1.4, zorder=4)
    if (R > RP) and (R <= 6.0):
        wf = float(omega_eq(R) / OM_H)
        axW.plot([R], [wf], "o", color=AMBER, ms=4.8, mec="white", mew=0.7, zorder=8)
        axW.axvline(R, color=AMBER, lw=0.8, ls=":", zorder=1)
    axW.text(0.985, 0.92, f"$\\Omega_H = a/(r_+^2+a^2) = {OM_H:.4f}/M$",
             transform=axW.transAxes, ha="right", va="top", fontsize=6.6,
             color=SLATE, bbox=dict(facecolor="white", alpha=0.7, edgecolor="none", pad=0.8))


# ------------------------------------------------------------------ frame
def frame(eta_now, path, dpi=100, figsize=(11.0, 3.95)):
    fig = plt.figure(figsize=figsize, dpi=dpi)
    gs = GridSpec(1, 3, width_ratios=[1.0, 1.0, 1.25], wspace=0.28,
                  left=0.035, right=0.985, bottom=0.135, top=0.795)
    axA = fig.add_subplot(gs[0, 0])
    axB = fig.add_subplot(gs[0, 1])
    gsC = GridSpecFromSubplotSpec(2, 1, subplot_spec=gs[0, 2],
                                  height_ratios=[2.55, 1.0], hspace=0.55)
    axC = fig.add_subplot(gsC[0, 0])
    axW = fig.add_subplot(gsC[1, 0], sharex=axC)
    axC.tick_params(labelbottom=False)

    draw_panel_A(axA, eta_now)
    draw_panel_B(axB, eta_now)
    draw_panel_C(axC, axW, eta_now)

    fig.suptitle("Collapse of a rotating charged star into a Kerr–Newman black hole  "
                 r"($M=1$, $a/M=0.6$, $Q/M=0.6$)", fontsize=10.2, color=NAVY, y=0.985)
    fig.text(0.5, 0.918,
             rf"$\eta = {eta_now:.3f}$      $R/M = {R_eta(eta_now):.3f}$      "
             rf"$\rho_s/M = {rho_s(eta_now):.3f}$      $r_+/M = {RP:.3f}$      $r_-/M = {RM:.3f}$",
             ha="center", va="center", fontsize=8.4, color=SLATE)
    fig.text(0.5, 0.018,
             r"exact Kerr–Newman exterior ($M=1$, $a/M=0.6$, $Q/M=0.6$; $r_\pm=1.529M,\,0.471M$; "
             r"$\Omega_H=0.2224/M$, $\kappa=0.1961/M$);   "
             r"model: homologous oblate star surfaces $r=R(\eta)=4M\cos^2(\eta/2)$ in Kerr–Schild coordinates "
             r"(no closed-form rotating charged collapse to Kerr–Newman is known).",
             ha="center", va="bottom", fontsize=5.7, color=SLATE)
    fig.savefig(path)
    plt.close(fig)


ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def build_all(nframes=150):
    """Render all frames, then assemble MP4, GIF and the four-frame poster."""
    import glob, subprocess
    from PIL import Image

    outdir = os.path.join(ROOT, ".scratch", "kn_frames")
    os.makedirs(outdir, exist_ok=True)
    etas = np.linspace(0.0, np.pi, nframes)
    for k, e in enumerate(etas):
        frame(float(e), os.path.join(outdir, f"f{k:03d}.png"), dpi=100)
    print("frames:", nframes, "in", outdir)

    mp4 = os.path.join(ROOT, "results", "kn_collapse.mp4")
    subprocess.run(["ffmpeg", "-y", "-hide_banner", "-loglevel", "error",
                    "-framerate", "25", "-i", os.path.join(outdir, "f%03d.png"),
                    "-vf", "pad=ceil(iw/2)*2:ceil(ih/2)*2:0:0:white",
                    "-c:v", "libx264", "-pix_fmt", "yuv420p", "-crf", "19",
                    "-movflags", "+faststart", mp4], check=True)
    print("wrote", mp4)

    frames = sorted(glob.glob(os.path.join(outdir, "f*.png")))
    ims = [Image.open(f).convert("RGB").quantize(colors=96, method=Image.MEDIANCUT,
                                                 dither=Image.FLOYDSTEINBERG)
           for f in frames]
    durs = [40] * (len(ims) - 1) + [1200]
    gif = os.path.join(ROOT, "results", "kn_collapse.gif")
    ims[0].save(gif, save_all=True, append_images=ims[1:], duration=durs,
                loop=0, optimize=True, disposal=1)
    print("wrote", gif)

    idx = [0, 45, 79, 110]
    ims4 = [Image.open(os.path.join(outdir, f"f{k:03d}.png")).convert("RGB") for k in idx]
    w, h = ims4[0].size
    sheet = Image.new("RGB", (2*w, 2*h), "white")
    for j, im in enumerate(ims4):
        sheet.paste(im, ((j % 2) * w, (j // 2) * h))
    sheet = sheet.resize((int(2*w*0.85), int(2*h*0.85)), Image.LANCZOS)
    poster = os.path.join(ROOT, "results", "kn_collapse_poster.jpg")
    sheet.save(poster, quality=88, optimize=True)
    print("wrote", poster)


if __name__ == "__main__":
    if len(sys.argv) >= 3 and sys.argv[1] == "one":
        frame(float(sys.argv[2]), sys.argv[3], dpi=int(os.environ.get("FDPI", "100")))
        print("wrote", sys.argv[3])
    else:
        build_all(int(os.environ.get("NFRAMES", "150")))
