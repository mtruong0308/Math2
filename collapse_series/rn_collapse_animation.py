#!/usr/bin/env python3
"""
Collapse of a charged star into a Reissner-Nordstrom black hole.

Exact charged thin-shell model (Israel junction conditions), units G = c = 1,
M = 1, Q = 0.8 M (so r_+ = 1.6 M, r_- = 0.4 M).

Exterior Reissner-Nordstrom metric:
  ds^2 = -f(r) dt^2 + dr^2/f(r) + r^2 dOmega^2,   f(r) = 1 - 2M/r + Q^2/r^2.
Horizons r_pm = M +- sqrt(M^2 - Q^2); surface gravity kappa = (r_+ - r_-)/(2 r_+^2);
photon sphere r_ph = (3M + sqrt(9M^2 - 8Q^2))/2.

Thin charged dust shell: interior Minkowski, exterior RN, rest mass m and charge Q.
Israel junction:
  sqrt(1 + Rdot^2) - sqrt(f(R) + Rdot^2) = m/R,
which integrates to
  M = m sqrt(1 + Rdot^2) - m^2/(2R) + Q^2/(2R).
Rest at R0 = 4M fixes m = R0 (1 - sqrt(f(R0))) = 1.0606123 M.  Then
  Rdot^2 = (1 - A^2) (R0 - R)(R - R2)/R^2,   A = M/m,
  R2 = -B/(1 + A),  B = (m^2 - Q^2)/(2m),
with closed-form clock eta in [0, pi] (rescaled so eta = pi at R = 0):
  x = eta_end * eta / pi,  eta_end = arccos(-c0/d0),
  R(eta) = c0 + d0 cos x,  tau(eta) = (c0 x + d0 sin x)/sqrt(1 - A^2),
  c0 = (R0 + R2)/2,  d0 = (R0 - R2)/2.
Maximal extension: R crosses r_+ at eta = 1.94791 and r_- at eta = 2.70970.

Ingoing RN Eddington-Finkelstein (v, r):  ds^2 = -f dv^2 + 2 dv dr + r^2 dOmega^2,
outgoing radial null rays dv/dr = 2/f(r); v = t + r_*, with
  r_* = r + [r_+^2 ln|r - r_+| - r_-^2 ln|r - r_-|]/(r_+ - r_-).
Redshift of an outgoing radial photon emitted by the shell:
  1 + z = u^t - u^r/f = 1/(sqrt(f + Rdot^2) + Rdot),    dv/dtau = 1/(sqrt(f+Rdot^2) - Rdot),
  u_ret = integral (1+z) dtau,  1 + z ~ C exp(kappa u_ret),  C = 0.0025537.
"""
import os, sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec, GridSpecFromSubplotSpec
from matplotlib.patches import Circle
from matplotlib.colors import LinearSegmentedColormap, to_rgb
from matplotlib.collections import LineCollection
from scipy.integrate import solve_ivp, cumulative_trapezoid
from scipy.interpolate import interp1d

# ----------------------------------------------------------------- palette
NAVY     = "#1B2A49"
TEAL     = "#0F766E"
AMBER    = "#B45309"
SLATE    = "#4B5563"
SOFTBLUE = "#EEF3F9"
SOFTAMBER= "#FDF6E7"
RULE     = "#CBD5E1"
CRIMSON  = "#9F1239"

STAR_CMAP = LinearSegmentedColormap.from_list(
    "star", ["#FFFDE7", "#FEF08A", "#FBBF24", "#F97316", "#B45309", "#7C2D12"])
WAVE_CMAP = LinearSegmentedColormap.from_list(
    "wave", ["#38BDF8", "#FDE047", "#FB923C", "#B91C1C"])

# ----------------------------------------------------------------- physics (M = 1)
M       = 1.0
Q       = 0.8
R0      = 4.0
RP      = M + np.sqrt(M**2 - Q**2)            # 1.6
RM      = M - np.sqrt(M**2 - Q**2)            # 0.4
KAPPA   = (RP - RM) / (2.0 * RP * RP)         # 0.234375
R_PH    = (3.0 * M + np.sqrt(9.0*M*M - 8.0*Q*Q)) / 2.0

def f_rn(r):
    return 1.0 - 2.0*M/r + Q*Q/(r*r)

M_SHELL = R0 * (1.0 - np.sqrt(f_rn(R0)))
A_SHELL = M / M_SHELL
ONE_M_A2 = 1.0 - A_SHELL*A_SHELL
B_SHELL = (M_SHELL*M_SHELL - Q*Q) / (2.0*M_SHELL)
R2      = -B_SHELL / (1.0 + A_SHELL)
C0      = (R0 + R2) / 2.0
D0      = (R0 - R2) / 2.0
ETA_END = np.arccos(-C0 / D0)
TAU_END = (C0*ETA_END + D0*np.sin(ETA_END)) / np.sqrt(ONE_M_A2)
ETA_HP  = np.pi * np.arccos((RP - C0) / D0) / ETA_END
ETA_HM  = np.pi * np.arccos((RM - C0) / D0) / ETA_END

def R_eta(e):
    x = ETA_END * e / np.pi
    return C0 + D0 * np.cos(x)

def tau_eta(e):
    x = ETA_END * e / np.pi
    return (C0*x + D0*np.sin(x)) / np.sqrt(ONE_M_A2)

def dtau_deta(e):
    return R_eta(e) * (ETA_END / np.pi) / np.sqrt(ONE_M_A2)

def Rdot_eta(e):
    x = ETA_END * e / np.pi
    return -D0 * np.sqrt(ONE_M_A2) * np.sin(x) / R_eta(e)

def one_plus_z(e):
    r = R_eta(e)
    ff = f_rn(r)
    u = Rdot_eta(e)
    if ff <= 0.0:
        return np.nan
    return 1.0 / (np.sqrt(ff + u*u) + u)

def dv_dtau(e):
    r = R_eta(e)
    ff = f_rn(r)
    u = Rdot_eta(e)
    return 1.0 / (np.sqrt(max(ff + u*u, 0.0)) - u)

# advanced time v(eta) by ODE integration (finite through both horizons)
def _dv_deta(e):
    return dv_dtau(e) * dtau_deta(e)
_solv = solve_ivp(lambda e, y: [_dv_deta(e)], [0.0, np.pi], [0.0],
                  dense_output=True, rtol=1e-11, atol=1e-13)

def v_eta(e):
    return float(_solv.sol(e)[0])

# inverse retarded-time grid: eta(u) for 0 <= u <= UMAX
UMAX = 55.0
def _deta_du(u, y):
    e = y[0]
    z = one_plus_z(e)
    return [1.0 / (z * dtau_deta(e))]
_solu = solve_ivp(_deta_du, [0.0, UMAX], [0.0], dense_output=True,
                  rtol=1e-10, atol=1e-12, max_step=0.05)
U_GRID   = np.linspace(0.0, UMAX, 2600)
ETA_GRID = _solu.sol(U_GRID)[0]
Z_GRID   = np.array([one_plus_z(e) for e in ETA_GRID])
TAU_GRID = np.array([tau_eta(e) for e in ETA_GRID])
PHASE    = 4.0 * np.pi * TAU_GRID          # omega_em = 4 pi / M, 2 cycles per unit tau
C_ASYM   = 0.0025537                        # lim (1+z) exp(-kappa u_ret)

# v as a function of eta on a fine grid for the worldtube
ETA_FINE = np.linspace(0.0, np.pi, 3000)
V_FINE   = np.array([v_eta(e) for e in ETA_FINE])
R_FINE   = R_eta(ETA_FINE)
V_END    = float(V_FINE[-1])
V_HOR    = float(v_eta(ETA_HP))

# escaping and trapped radial null rays
RMAX, VMAX = 5.30, 30.0
ETA_ESC  = [0.25, 0.55, 0.85, 1.15, 1.35, 1.48]
ETA_TRAP = [2.05, 2.30, 2.55, 2.75]

def escape_ray(e, n=600):
    re, ve = float(R_eta(e)), v_eta(e)
    r = np.linspace(re, RMAX, n)
    integ = 2.0 / f_rn(r)
    v = ve + np.concatenate([[0.0], cumulative_trapezoid(integ, r)])
    return r, v

def trap_ray(e, n=600):
    re, ve = float(R_eta(e)), v_eta(e)
    r = np.linspace(re, RM + 1e-4, n)
    integ = 2.0 / f_rn(r)                 # negative inside r_+
    cum = np.concatenate([[0.0], cumulative_trapezoid(integ, r)])
    v = ve - (cum[-1] - cum)              # equals ve at r = re, -> infinity at r -> r_-
    m = v <= VMAX
    return r[m], v[m]

RAYS_ESC  = [escape_ray(e) for e in ETA_ESC]
RAYS_TRAP = [trap_ray(e) for e in ETA_TRAP]

# star gradient grid
_N = 320
_g = np.linspace(-1.0, 1.0, _N)
_Xg, _Yg = np.meshgrid(_g, _g)
_QG = np.sqrt(_Xg*_Xg + _Yg*_Yg)


def draw_panel_A(ax, eta_now):
    ax.set_xlim(0.0, RMAX); ax.set_ylim(0.0, VMAX)
    ax.set_xlabel(r"$r/M$", fontsize=8, labelpad=1.5)
    ax.set_ylabel(r"$v/M$   (advanced time)", fontsize=8, labelpad=1.5)
    ax.set_title("spacetime diagram (ingoing Eddington–Finkelstein)", fontsize=8.2,
                 color=NAVY, pad=4)
    ax.tick_params(labelsize=7, length=2.5, pad=1.5)
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    for s in ("left", "bottom"):
        ax.spines[s].set_color(RULE)

    # star worldtube 0 <= r <= R(v)
    vv = np.linspace(0.0, V_END, 500)
    Rv = np.interp(vv, V_FINE, R_FINE)
    ax.fill_betweenx(vv, 0.0, Rv, color="#FDE68A", alpha=0.42, lw=0, zorder=1)

    # escaping / trapped rays
    for r, v in RAYS_TRAP:
        ax.plot(r, v, color=CRIMSON, lw=0.95, alpha=0.85, zorder=2)
    for r, v in RAYS_ESC:
        ax.plot(r, v, color=TEAL, lw=0.95, alpha=0.85, zorder=2)

    # outer and inner horizons at r_+ and r_-
    ax.plot([RP, RP], [0.0, VMAX], color=NAVY, lw=1.35, ls=(0, (4.5, 2.5)), zorder=5)
    ax.plot([RM, RM], [0.0, VMAX], color=TEAL, lw=1.05, ls=(0, (5.0, 2.0, 1.4, 2.0)), zorder=5)
    ax.text(RP + 0.12, VMAX - 0.55, "outer horizon\n$r_+$", color=NAVY, fontsize=6.5,
            ha="left", va="top", linespacing=1.05, zorder=7)
    ax.text(RM + 0.12, 27.6, "inner horizon\n$r_-$", color=TEAL, fontsize=6.3,
            ha="left", va="top", linespacing=1.05, zorder=7)

    # timelike singularity at r = 0 after the shell arrives
    ax.plot([0.0, 0.0], [V_END, VMAX], color="#7F1D1D", lw=3.2,
            solid_capstyle="butt", zorder=6)
    ax.text(0.18, V_END + 0.55, "singularity", color="#7F1D1D", fontsize=6.3,
            ha="left", va="bottom", zorder=7)

    # shell worldline
    ax.plot(R_FINE, V_FINE, color=AMBER, lw=1.1, alpha=0.35, zorder=3)
    k = int(np.searchsorted(ETA_FINE, eta_now))
    k = min(max(k, 1), len(ETA_FINE))
    ax.plot(R_FINE[:k], V_FINE[:k], color=AMBER, lw=2.3, zorder=4,
            solid_capstyle="round")
    ax.plot([R_eta(eta_now)], [v_eta(eta_now)], "o", color=AMBER, ms=5.2,
            mec="white", mew=0.8, zorder=8)

    ax.text(0.985, 0.035, "teal: escaping light   crimson: trapped light",
            transform=ax.transAxes, ha="right", va="bottom", fontsize=5.9,
            color=SLATE,
            bbox=dict(facecolor="white", alpha=0.72, edgecolor="none", pad=1.0))


def draw_panel_B(ax, eta_now):
    R = float(R_eta(eta_now))
    inside = R < RP
    ax.set_xlim(-4.8, 4.8); ax.set_ylim(-4.8, 4.8)
    ax.set_aspect("equal")
    ax.set_xticks([]); ax.set_yticks([])
    for s in ax.spines.values():
        s.set_visible(False)
    ax.set_title("spatial slice: the charged star shrinks", fontsize=8.2,
                 color=NAVY, pad=4)

    # black-hole interior between the horizons
    ax.add_patch(Circle((0.0, 0.0), RP, facecolor="#0B1220", alpha=0.93,
                        edgecolor="none", zorder=1))

    # star disc with radial gradient
    if R > 1e-4:
        rgba = STAR_CMAP(np.clip(_QG, 0.0, 1.0))
        if inside:
            rgba[..., 0] *= 0.72
            rgba[..., 1] *= 0.38
            rgba[..., 2] *= 0.26
        edge = np.clip((1.0 - _QG) / (0.035/ max(R, 0.2) + 0.03), 0.0, 1.0)
        rgba[..., 3] = edge
        ax.imshow(rgba, extent=(-R, R, -R, R), origin="lower",
                  interpolation="bilinear", zorder=2, aspect="equal")

    # reference circles: outer horizon r_+ dashed, inner r_- dotted
    ax.add_patch(Circle((0.0, 0.0), RP, fill=False, edgecolor=NAVY, lw=1.2,
                        ls=(0, (4.0, 2.4)), zorder=4))
    ax.add_patch(Circle((0.0, 0.0), RM, fill=False, edgecolor=TEAL, lw=1.0,
                        ls=(0, (2.2, 1.8)), zorder=4))
    ax.text(1.26, 1.50, r"$r_+$", color=NAVY, fontsize=7.0, zorder=5)
    ax.text(0.30, 0.30, r"$r_-$", color=TEAL, fontsize=6.6, zorder=5)

    # charge markers on the shell and radial electric-field arrows outside
    if R > 0.12:
        for j in range(12):
            th = 2.0*np.pi*j/12.0 + 0.13
            ax.text((R + 0.10)*np.cos(th), (R + 0.10)*np.sin(th), "+",
                    color=AMBER, fontsize=6.5, ha="center", va="center",
                    zorder=5.5)
    if not inside:
        L = min(0.85, 0.22 + 0.9*Q/(R*R))
        for j in range(8):
            th = 2.0*np.pi*j/8.0 + 0.35
            r0 = R + 0.22
            r1 = r0 + L
            ax.annotate("", xy=(r1*np.cos(th), r1*np.sin(th)),
                        xytext=(r0*np.cos(th), r0*np.sin(th)),
                        arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.9,
                                        alpha=0.85), zorder=4.5)

    # photon wavelets while the surface is outside the outer horizon
    if (not inside) and R > 0.15:
        zp = float(one_plus_z(eta_now))
        col = WAVE_CMAP(np.clip(np.log10(max(zp, 1.0))/3.0, 0.0, 1.0))
        s = np.linspace(0.0, 1.0, 55)
        for th in np.linspace(0.0, 2.0*np.pi, 7)[:-1] + 0.35:
            rr = R + 0.18 + 0.55*s
            ang = th + 0.085*np.sin(2.0*np.pi*2.5*s)*(1.0/(0.6 + rr*0.25))
            ax.plot(rr*np.cos(ang), rr*np.sin(ang), color=col, lw=1.0,
                    alpha=0.9, zorder=5, solid_capstyle="round")

    # readouts
    ax.text(-4.65, 4.52, rf"$R/M = {R:.2f}$", fontsize=7.4, color=NAVY, va="top")
    ax.text(-4.65, 4.02, rf"$\tau/M = {tau_eta(eta_now):.2f}$", fontsize=7.4,
            color=SLATE, va="top")
    ax.text(-4.65, -4.55, rf"$Q/M = {Q:.2f}$", fontsize=7.4, color=TEAL, va="bottom")
    if not inside:
        zp = float(one_plus_z(eta_now))
        ax.text(4.65, -4.55, rf"$1+z = {zp:.2f}$", fontsize=7.4, color=AMBER,
                va="bottom", ha="right")
    else:
        ax.text(4.65, -4.55, "no signal escapes", fontsize=7.4, color=CRIMSON,
                va="bottom", ha="right")


def draw_panel_C(ax, axw, eta_now):
    ax.set_xlim(0.0, UMAX); ax.set_ylim(1.0, 2200.0)
    ax.set_yscale("log")
    ax.set_ylabel(r"$1+z$   (redshift of shell light)", fontsize=8, labelpad=1.5)
    ax.set_title("arrival at infinity: RN redshift", fontsize=8.2, color=NAVY, pad=4)
    ax.tick_params(labelsize=7, length=2.5, pad=1.5)
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    for s in ("left", "bottom"):
        ax.spines[s].set_color(RULE)

    ax.plot(U_GRID, Z_GRID, color=NAVY, lw=1.45, zorder=4)
    xx = np.linspace(0.0, UMAX, 200)
    ax.plot(xx, C_ASYM*np.exp(KAPPA*xx), color=AMBER, lw=0.95, ls=(0, (3.5, 2.5)),
            zorder=3)
    ax.text(0.975, 0.95, r"$\propto e^{\kappa u_{\rm ret}}$", transform=ax.transAxes,
            ha="right", va="top", fontsize=7.0, color=AMBER)
    ax.axhline(1.0, color=RULE, lw=0.6, zorder=0)

    eu = float(eta_now)
    if eu < ETA_HP - 1e-9:
        # u_ret at the current eta by quadrature on the grid
        uu = float(np.interp(eu, ETA_GRID[:], U_GRID[:])) if eu <= ETA_GRID[-1] else UMAX
        # better: integrate from dense u-grid inverse: eta(u) is monotone; use solve result
        zz = float(one_plus_z(eu))
        # compute u by integrating d u / d eta
        from scipy.integrate import quad
        uu = quad(lambda e: one_plus_z(e)*dtau_deta(e), 0.0, eu, limit=200)[0]
        if uu <= UMAX:
            ax.axvline(uu, color=TEAL, lw=0.8, ls=":", zorder=2)
            if zz <= 2200.0:
                ax.plot([uu], [zz], "o", color=AMBER, ms=5.2, mec="white", mew=0.8,
                        zorder=8)
            ax.text(0.035, 0.95,
                    rf"$1+z = {zz:.2f}$" + "\n" + rf"$\kappa = {KAPPA:.4f}/M$",
                    transform=ax.transAxes, va="top", ha="left", fontsize=7.1,
                    color=NAVY, linespacing=1.25)
    else:
        ax.text(0.035, 0.95, "surface is inside the outer horizon:\nno outgoing signal reaches infinity",
                transform=ax.transAxes, va="top", ha="left", fontsize=7.1,
                color=CRIMSON, linespacing=1.25)

    # wave train strip
    axw.set_xlim(0.0, UMAX); axw.set_ylim(-1.15, 1.15)
    axw.set_yticks([])
    axw.tick_params(labelsize=7, length=2.5, pad=1.5)
    axw.set_xlabel(r"$u_{\rm ret}/M$   (retarded time at infinity)", fontsize=8, labelpad=1.5)
    for s in ("top", "right", "left"):
        axw.spines[s].set_visible(False)
    axw.spines["bottom"].set_color(RULE)
    xw = U_GRID
    yw = 0.82*np.sin(PHASE)
    pts = np.array([xw, yw]).T.reshape(-1, 1, 2)
    segs = np.concatenate([pts[:-1], pts[1:]], axis=1)
    lc = LineCollection(segs, cmap=WAVE_CMAP, norm=plt.Normalize(0.0, 1.0), lw=1.15)
    zloc = np.exp(np.interp(0.5*(xw[:-1]+xw[1:]), U_GRID, np.log(Z_GRID)))
    lc.set_array(np.clip(np.log10(zloc)/3.0, 0.0, 1.0))
    axw.add_collection(lc)
    if eu < ETA_HP - 1e-9:
        from scipy.integrate import quad
        uu = quad(lambda e: one_plus_z(e)*dtau_deta(e), 0.0, eu, limit=200)[0]
        if uu <= UMAX:
            axw.axvline(uu, color=TEAL, lw=0.8, ls=":", zorder=2)
    axw.text(0.992, 0.86, "wavelength stretches", transform=axw.transAxes,
             ha="right", va="top", fontsize=6.0, color=SLATE)


def frame(eta_now, path, dpi=100, figsize=(11.0, 3.95)):
    fig = plt.figure(figsize=figsize, dpi=dpi)
    gs = GridSpec(1, 3, width_ratios=[1.22, 0.92, 1.06], wspace=0.30,
                  left=0.047, right=0.988, bottom=0.135, top=0.795)
    axA = fig.add_subplot(gs[0, 0])
    axB = fig.add_subplot(gs[0, 1])
    gsC = GridSpecFromSubplotSpec(2, 1, subplot_spec=gs[0, 2],
                                  height_ratios=[2.55, 1.0], hspace=0.52)
    axC = fig.add_subplot(gsC[0, 0])
    axW = fig.add_subplot(gsC[1, 0], sharex=axC)
    axC.tick_params(labelbottom=False)

    draw_panel_A(axA, eta_now)
    draw_panel_B(axB, eta_now)
    draw_panel_C(axC, axW, eta_now)

    fig.suptitle("Collapse of a charged star into a Reissner–Nordström black hole  "
                 r"($M=1$, $Q/M=0.8$)", fontsize=10.2, color=NAVY, y=0.985)
    fig.text(0.5, 0.918,
             rf"$\eta = {eta_now:.3f}$      $\tau/M = {tau_eta(eta_now):.3f}$      "
             rf"$R/M = {R_eta(eta_now):.3f}$      "
             r"$r_+/M = 1.6$      $r_-/M = 0.4$",
             ha="center", va="center", fontsize=8.6, color=SLATE)
    fig.text(0.5, 0.018,
             r"exact charged thin-shell collapse: Minkowski interior, Reissner–Nordström exterior "
             r"($M=1$, $Q/M=0.8$; $r_\pm=1.6M,\,0.4M$; $\kappa=0.234375/M$);   "
             r"shell starts from rest at $R_0=4M$, crosses $r_+$ at $\eta=1.948$ and $r_-$ at $\eta=2.710$.",
             ha="center", va="bottom", fontsize=5.9, color=SLATE)
    fig.savefig(path)
    plt.close(fig)


ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def build_all(nframes=150):
    """Render all frames, then assemble MP4, GIF and the four-frame poster."""
    import glob, subprocess
    from PIL import Image

    outdir = os.path.join(ROOT, ".scratch", "rn_frames")
    os.makedirs(outdir, exist_ok=True)
    etas = np.linspace(0.0, np.pi, nframes)
    for k, e in enumerate(etas):
        frame(float(e), os.path.join(outdir, f"f{k:03d}.png"), dpi=100)
    print("frames:", nframes, "in", outdir)

    mp4 = os.path.join(ROOT, "results", "rn_collapse.mp4")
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
    gif = os.path.join(ROOT, "results", "rn_collapse.gif")
    ims[0].save(gif, save_all=True, append_images=ims[1:], duration=durs,
                loop=0, optimize=True, disposal=1)
    print("wrote", gif)

    # four-frame poster: eta = 0, 0.949, 1.940, 2.530
    idx = [0, 45, 92, 120]
    ims4 = [Image.open(os.path.join(outdir, f"f{k:03d}.png")).convert("RGB") for k in idx]
    w, h = ims4[0].size
    sheet = Image.new("RGB", (2*w, 2*h), "white")
    for j, im in enumerate(ims4):
        sheet.paste(im, ((j % 2) * w, (j // 2) * h))
    sheet = sheet.resize((int(2*w*0.85), int(2*h*0.85)), Image.LANCZOS)
    poster = os.path.join(ROOT, "results", "rn_collapse_poster.jpg")
    sheet.save(poster, quality=88, optimize=True)
    print("wrote", poster)


if __name__ == "__main__":
    if len(sys.argv) >= 3 and sys.argv[1] == "one":
        frame(float(sys.argv[2]), sys.argv[3], dpi=int(os.environ.get("FDPI", "100")))
        print("wrote", sys.argv[3])
    else:
        build_all(int(os.environ.get("NFRAMES", "150")))
