#!/usr/bin/env python3
"""
Oppenheimer-Snyder collapse: a homogeneous pressureless dust ball of initial
radius R0 = 4M (compactness 2M/R0 = 1/2) collapses from rest to a black hole.

Units G = c = 1, M = 1 (so the Schwarzschild radius is 2M = 2).

Exact solution (Oppenheimer & Snyder 1939):
  interior  ds^2 = -d tau^2 + a(tau)^2 (d chi^2 + sin^2 chi dOmega^2), 0<=chi<=chi0
  a(eta)    = (a_m/2)(1 + cos eta),   tau(eta) = (a_m/2)(eta + sin eta)
  a_m       = 2M / sin^3 chi0,        chi0 = pi/4  ->  a_m = 4 sqrt(2) M
  surface   R(eta) = a(eta) sin chi0 = 2M (1 + cos eta):  R(0)=4M, R(pi/2)=2M, R(pi)=0
  boundary  dR/dtau = - tan(eta/2)/sqrt(2),  E = sqrt(1-2M/R0) = 1/sqrt(2)

Exterior Schwarzschild in ingoing Eddington-Finkelstein (v, r):
  v = t + r*,  r* = r + 2M ln|r/2M - 1|,
  dv/dtau = 1/(E - dR/dtau),      v(eta) closed form below,
  outgoing null rays:  dv/dr = 2/(1 - 2M/r),
  redshift of light emitted at the surface:  1 + z = du/dtau = 1/(E + dR/dtau)
                                                = sqrt(2)/(1 - tan(eta/2)),
  retarded time u = v - 2 r*(R)  -> u -> infinity as eta -> pi/2 (horizon crossing).

Event horizon: in the interior it is the outgoing null ray chi = eta - pi/4,
starting at the centre at eta = pi/4 and meeting the surface at eta = pi/2.
In the (v, r) chart:  r_h(eta) = a(eta) sin(eta - pi/4),  v_h(eta) = v_s(2 eta - pi/2).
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

# ----------------------------------------------------------------- palette
NAVY     = "#1B2A49"
TEAL     = "#0F766E"
AMBER    = "#B45309"
SLATE    = "#4B5563"
SOFTBLUE = "#EEF3F9"
SOFTAMBER= "#FDF6E7"
RULE     = "#CBD5E1"
CRIMSON  = "#9F1239"

# ----------------------------------------------------------------- physics (M=1)
CHI0 = np.pi / 4.0
AM   = 2.0 / np.sin(CHI0) ** 3          # 4 sqrt(2)

def a_eta(e):
    return 0.5 * AM * (1.0 + np.cos(e))

def tau_eta(e):
    return 0.5 * AM * (e + np.sin(e))

def R_eta(e):
    return a_eta(e) * np.sin(CHI0)       # 2 (1 + cos e)

def v_eta(e):
    t = np.tan(0.5 * e)
    return 4.0*np.log1p(t) - 2.0*np.log1p(t*t) + 4.0*e + 4.0*(1.0+t)/(1.0+t*t) - 4.0

def one_plus_z(e):
    return np.sqrt(2.0) / (1.0 - np.tan(0.5 * e))

def u_ret(e):
    r = R_eta(e)
    return v_eta(e) - 2.0*r - 4.0*np.log(np.abs(r/2.0 - 1.0)) + 8.0

ETA_FINE = np.linspace(0.0, np.pi, 4000)
V_FINE   = v_eta(ETA_FINE)
R_FINE   = R_eta(ETA_FINE)
V_H      = float(v_eta(np.pi / 2.0))          # 7.66948
V_SING   = float(v_eta(np.pi))                # 8.56637
V_MINSING= float(v_eta(3.0 * np.pi / 4.0))    # 8.49438

def R_of_v(vv):
    return np.interp(vv, V_FINE, R_FINE)

# interior branch of the event horizon, (r_h, v_h) from (0,0) to (2, V_H)
_EH = np.linspace(np.pi/4.0, np.pi/2.0, 400)
R_HOR = a_eta(_EH) * np.sin(_EH - np.pi/4.0)
V_HOR = v_eta(2.0*_EH - np.pi/2.0)

# outgoing null rays from the surface
ETA_ESC  = [0.22, 0.50, 0.80, 1.05, 1.25, 1.40, 1.49, 1.545]
ETA_TRAP = [1.92, 2.12, 2.42, 2.75]

RMAX, VMAX = 5.30, 10.20

def escape_ray(e, n=600):
    re, ve = R_eta(e), v_eta(e)
    r = np.linspace(re, RMAX, n)
    v = ve + 2.0*((r - re) + 2.0*np.log((r - 2.0)/(re - 2.0)))
    return r, v

def trap_ray(e, n=600):
    re, ve = R_eta(e), v_eta(e)
    r = np.linspace(re, 0.0, n)
    v = ve + 2.0*((r - re) + 2.0*np.log(np.abs(r - 2.0)/np.abs(re - 2.0)))
    return r, v

RAYS_ESC  = [escape_ray(e) for e in ETA_ESC]
RAYS_TRAP = [trap_ray(e) for e in ETA_TRAP if trap_ray(e)[1][-1] < VMAX + 0.05]

# redshift curve and wave train (retarded time at infinity)
_ec = np.linspace(0.0, np.pi/2.0 - 1e-7, 6000)
_uc = u_ret(_ec)
_zc = one_plus_z(_ec)
_m  = (_uc <= 42.0)
UC, ZC, EC = _uc[_m], _zc[_m], _ec[_m]
UMAX = 40.0
CINF = float(np.log(one_plus_z(np.pi/2.0 - 1e-6)) - u_ret(np.pi/2.0 - 1e-6)/4.0)  # ~ -2.569

U_GRID   = np.linspace(0.0, UMAX, 2600)
ETA_GRID = np.interp(U_GRID, UC, EC)
TAU_GRID = tau_eta(ETA_GRID)
PHASE    = 2.0*np.pi*2.0*TAU_GRID     # 2 cycles per unit of proper time

# star colour map for the comoving-slice panel
STAR_CMAP = LinearSegmentedColormap.from_list(
    "star", ["#FFFDE7", "#FEF08A", "#FBBF24", "#F97316", "#B45309", "#7C2D12"])
_N = 320
_xg = np.linspace(-4.8, 4.8, _N)
_X, _Y = np.meshgrid(_xg, _xg)
_RHO = np.sqrt(_X*_X + _Y*_Y)

# gradient colours along the wave strip (blue/teal -> amber -> dark red)
WAVE_CMAP = LinearSegmentedColormap.from_list("wave", ["#38BDF8", "#FDE047", "#FB923C", "#B91C1C"])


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

    # star worldtube
    vv = np.linspace(0.0, V_SING, 400)
    ax.fill_betweenx(vv, 0.0, R_of_v(vv), color="#FDE68A", alpha=0.42, lw=0, zorder=1)
    # inside-horizon shading (r < 2, v > V_H)
    ax.fill_betweenx([V_H, VMAX], 0.0, 2.0, color="#E2E8F0", alpha=0.55, lw=0, zorder=0)

    # trapped / escaping outgoing rays
    for r, v in RAYS_TRAP:
        ax.plot(r, v, color=CRIMSON, lw=0.95, alpha=0.85, zorder=2)
    for r, v in RAYS_ESC:
        ax.plot(r, v, color=TEAL, lw=0.95, alpha=0.85, zorder=2)

    # horizon: interior null curve + exterior vertical line r = 2
    ax.plot(R_HOR, V_HOR, color=NAVY, lw=1.5, ls=(0, (4.5, 2.5)), zorder=5)
    ax.plot([2.0, 2.0], [V_H, VMAX], color=NAVY, lw=1.5, ls=(0, (4.5, 2.5)), zorder=5)
    ax.text(2.12, 9.55, "event horizon\n$r=2M$", color=NAVY, fontsize=6.8,
            ha="left", va="top", linespacing=1.05)
    # singularity
    ax.plot([0.0, 0.0], [V_MINSING, VMAX], color="#7F1D1D", lw=3.0,
            solid_capstyle="butt", zorder=6)
    ax.text(0.14, VMAX - 0.12, "singularity", color="#7F1D1D", fontsize=6.3,
            ha="left", va="top")

    # surface worldline
    ax.plot(R_FINE, V_FINE, color=AMBER, lw=1.1, alpha=0.35, zorder=3)
    k = int(np.searchsorted(ETA_FINE, eta_now))
    k = min(max(k, 1), len(ETA_FINE))
    ax.plot(R_FINE[:k], V_FINE[:k], color=AMBER, lw=2.3, zorder=4,
            solid_capstyle="round")
    ax.plot([R_eta(eta_now)], [v_eta(eta_now)], "o", color=AMBER, ms=5.2,
            mec="white", mew=0.8, zorder=8)
    # crossing marker
    ax.plot([2.0], [V_H], marker="o", ms=3.6, color=NAVY, zorder=7)

    # small legend
    ax.text(0.985, 0.035, "teal: escaping light   crimson: trapped light",
            transform=ax.transAxes, ha="right", va="bottom", fontsize=5.9,
            color=SLATE,
            bbox=dict(facecolor="white", alpha=0.72, edgecolor="none", pad=1.0))


def draw_panel_B(ax, eta_now):
    R = float(R_eta(eta_now))
    ax.set_xlim(-4.8, 4.8); ax.set_ylim(-4.8, 4.8)
    ax.set_aspect("equal")
    ax.set_xticks([]); ax.set_yticks([])
    for s in ax.spines.values():
        s.set_visible(False)
    ax.set_title("comoving slice: the star shrinks", fontsize=8.2, color=NAVY, pad=4)

    inside = (R < 2.0)
    # black hole interior / shadow disc (always behind the star)
    ax.add_patch(Circle((0.0, 0.0), 2.0, facecolor="#0B1220", alpha=0.93,
                        edgecolor="none", zorder=1))

    # the star as a radial-gradient disc; once inside the horizon it is
    # drawn as a dim red ember against the shadow
    if R > 1e-4:
        t = np.clip(_RHO / R, 0.0, 1.0)
        rgba = STAR_CMAP(t)
        if inside:
            rgba[..., 0] *= 0.72
            rgba[..., 1] *= 0.38
            rgba[..., 2] *= 0.26
        edge = np.clip((R - _RHO) / (0.035 + 0.03*R), 0.0, 1.0)
        rgba[..., 3] = edge
        ax.imshow(rgba, extent=(-4.8, 4.8, -4.8, 4.8), origin="lower",
                  interpolation="bilinear", zorder=2, aspect="equal")

    # reference circle at the Schwarzschild radius
    ax.add_patch(Circle((0.0, 0.0), 2.0, fill=False, edgecolor=NAVY, lw=1.15,
                        ls=(0, (4.0, 2.4)), zorder=4))
    ax.text(1.55, 1.72, r"$r=2M$", color=NAVY, fontsize=7.0, zorder=5)

    # photon wavelets leaving the surface (only while light can still escape)
    if eta_now < np.pi/2.0 - 1e-3 and R > 0.15:
        zp = float(one_plus_z(eta_now))
        col = WAVE_CMAP(np.clip(np.log10(zp)/3.0, 0.0, 1.0))
        s = np.linspace(0.0, 1.0, 60)
        for th in np.linspace(0.0, 2.0*np.pi, 7)[:-1] + 0.35:
            rr = R + 0.22 + 0.85*s
            ang = th + 0.085*np.sin(2.0*np.pi*2.5*s)*(1.0/(0.6+rr*0.25))
            ax.plot(rr*np.cos(ang), rr*np.sin(ang), color=col, lw=1.0, alpha=0.9,
                    zorder=5, solid_capstyle="round")

    # read-outs
    ax.text(-4.65, 4.52, rf"$R/M = {R:.2f}$", fontsize=7.4, color=NAVY, va="top")
    ax.text(-4.65, 4.02, rf"$\tau/M = {tau_eta(eta_now):.2f}$", fontsize=7.4,
            color=SLATE, va="top")
    if eta_now < np.pi/2.0:
        ax.text(-4.65, -4.55, rf"$1+z = {one_plus_z(eta_now):.2f}$", fontsize=7.4,
                color=AMBER, va="bottom")
    else:
        ax.text(-4.65, -4.55, "no signal escapes", fontsize=7.4, color=CRIMSON,
                va="bottom")


def draw_panel_C(ax, axw, eta_now):
    ax.set_xlim(0.0, UMAX); ax.set_ylim(1.0, 2200.0)
    ax.set_yscale("log")
    ax.set_ylabel(r"$1+z$   (redshift of surface light)", fontsize=8, labelpad=1.5)
    ax.set_title("arrival at infinity: exponential redshift", fontsize=8.2,
                 color=NAVY, pad=4)
    ax.tick_params(labelsize=7, length=2.5, pad=1.5)
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    for s in ("left", "bottom"):
        ax.spines[s].set_color(RULE)

    ax.plot(UC, ZC, color=NAVY, lw=1.5, zorder=4)
    xx = np.linspace(0.0, UMAX, 200)
    ax.plot(xx, np.exp(CINF + xx/4.0), color=AMBER, lw=0.95, ls=(0, (3.5, 2.5)),
            zorder=3)
    ax.text(25.5, 150.0, r"$\propto e^{\,u/4M}$", color=AMBER, fontsize=7.2)
    ax.axhline(1.0, color=RULE, lw=0.6, zorder=0)

    if eta_now < np.pi/2.0 - 1e-7:
        uu = float(u_ret(eta_now)); zz = float(one_plus_z(eta_now))
    else:
        uu = UMAX; zz = None
    if eta_now < np.pi/2.0:
        ax.axvline(min(uu, UMAX), color=TEAL, lw=0.8, ls=":", zorder=2)
    if zz is not None and uu <= UMAX and zz <= 2200.0:
        ax.plot([uu], [zz], "o", color=AMBER, ms=5.2, mec="white", mew=0.8, zorder=8)
    if zz is not None:
        ax.text(0.035, 0.95, rf"$1+z = {zz:.2f}$" + "\n" +
                rf"$\mathcal{{F}}/\mathcal{{F}}_0 = (1+z)^{{-2}} = {zz**-2:.3g}$",
                transform=ax.transAxes, va="top", ha="left", fontsize=7.1,
                color=NAVY, linespacing=1.25)
    else:
        ax.text(0.035, 0.95, "surface is inside the horizon:\nno outgoing signal reaches infinity",
                transform=ax.transAxes, va="top", ha="left", fontsize=7.1,
                color=CRIMSON, linespacing=1.25)

    # wave train strip: emitted phase as a function of arrival time
    axw.set_xlim(0.0, UMAX); axw.set_ylim(-1.15, 1.15)
    axw.set_yticks([])
    axw.tick_params(labelsize=7, length=2.5, pad=1.5)
    axw.set_xlabel(r"$u/M$   (retarded time at infinity)", fontsize=8, labelpad=1.5)
    for s in ("top", "right", "left"):
        axw.spines[s].set_visible(False)
    axw.spines["bottom"].set_color(RULE)
    # colour the wave by local redshift
    xw = U_GRID
    yw = 0.82*np.sin(PHASE)
    pts = np.array([xw, yw]).T.reshape(-1, 1, 2)
    segs = np.concatenate([pts[:-1], pts[1:]], axis=1)
    lc = LineCollection(segs, cmap=WAVE_CMAP, norm=plt.Normalize(0.0, 1.0), lw=1.15)
    zloc = np.exp(np.interp(0.5*(xw[:-1]+xw[1:]), UC, np.log(ZC)))
    lc.set_array(np.clip(np.log10(zloc)/3.0, 0.0, 1.0))
    axw.add_collection(lc)
    if eta_now < np.pi/2.0:
        axw.axvline(min(uu, UMAX), color=TEAL, lw=0.8, ls=":", zorder=2)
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

    fig.suptitle("Oppenheimer–Snyder collapse: a homogeneous dust star of radius "
                 r"$R_0 = 4M = 2r_s$ collapses to a black hole",
                 fontsize=10.2, color=NAVY, y=0.985)
    fig.text(0.5, 0.918,
             rf"$\eta = {eta_now:.3f}$      $\tau/M = {tau_eta(eta_now):.3f}$      "
             rf"$R/M = {R_eta(eta_now):.3f}$",
             ha="center", va="center", fontsize=8.6, color=SLATE)
    fig.text(0.5, 0.018,
             "exact Oppenheimer–Snyder solution (1939); units $G=c=1$, $M=1$, $\\chi_0=\\pi/4$;   "
             r"horizon starts at the centre at $\eta=\pi/4$, the surface crosses $r=2M$ at $\eta=\pi/2$, "
             r"the singularity forms at $\eta=\pi$.",
             ha="center", va="bottom", fontsize=6.2, color=SLATE)
    fig.savefig(path)
    plt.close(fig)


ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def build_all(nframes=150):
    """Render all frames, then assemble MP4, GIF and the four-frame poster."""
    import glob, subprocess
    from PIL import Image

    outdir = os.path.join(ROOT, ".scratch", "bh_frames")
    os.makedirs(outdir, exist_ok=True)
    etas = np.linspace(0.0, np.pi, nframes)
    for k, e in enumerate(etas):
        frame(float(e), os.path.join(outdir, f"f{k:03d}.png"), dpi=100)
    print("frames:", nframes, "in", outdir)

    mp4 = os.path.join(ROOT, "results", "black_hole_collapse.mp4")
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
    gif = os.path.join(ROOT, "results", "black_hole_collapse.gif")
    ims[0].save(gif, save_all=True, append_images=ims[1:], duration=durs,
                loop=0, optimize=True, disposal=1)
    print("wrote", gif)

    # four-frame poster: eta = 0, pi/4, 1.45, 1.95
    idx = [int(round(e * (nframes - 1) / np.pi)) for e in (0.0, np.pi/4, 1.45, 1.95)]
    ims4 = [Image.open(os.path.join(outdir, f"f{k:03d}.png")).convert("RGB") for k in idx]
    w, h = ims4[0].size
    sheet = Image.new("RGB", (2*w, 2*h), "white")
    for j, im in enumerate(ims4):
        sheet.paste(im, ((j % 2) * w, (j // 2) * h))
    sheet = sheet.resize((int(2*w*0.85), int(2*h*0.85)), Image.LANCZOS)
    poster = os.path.join(ROOT, "results", "black_hole_collapse_poster.jpg")
    sheet.save(poster, quality=88, optimize=True)
    print("wrote", poster)


if __name__ == "__main__":
    if len(sys.argv) >= 3 and sys.argv[1] == "one":
        frame(float(sys.argv[2]), sys.argv[3], dpi=int(os.environ.get("FDPI", "100")))
        print("wrote", sys.argv[3])
    else:
        build_all(int(os.environ.get("NFRAMES", "150")))
