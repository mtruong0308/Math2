#!/usr/bin/env python3
"""
Zeros of the Hurwitz zeta function zeta(s,a) as a runs from 1/2 to 1.

The animation shows the zeros of s |-> zeta(s,a) in the window
    -4.6 <= Re s <= 1.6 ,   |Im s| <= 30
for 81 values of a in [1/2, 1], on top of a phase portrait of zeta(s,a), with the
trails of the last frames.  Anchor facts used to build and to check it:
    zeta(s,1/2) = (2^s - 1) zeta(s)     ->  zeros at a=1/2 are
        {nontrivial zeros of zeta} U {-2,-4,-6,...} U {0} U {2*pi*i*k/log 2}
    zeta(s,1)   = zeta(s)               ->  zeros at a=1 are those of zeta.

Method
  1. zeta(s,a): Euler-Maclaurin in s (complex s and a, principal branches), with the
     analytic s-derivative.  Checked below against mpmath.zeta at generic points and
     against the Hurwitz functional equation for Re s < 0.
  2. Zeros: Newton from a 40 x 180 grid of seeds (complex, Re s > -2), a sign scan of
     the real axis for the real zeros, then every root polished in mpmath at 30 digits.
     The number of zeros in the box is checked independently by an argument-principle
     (winding) count on a 61 x 241 cell complex.
  3. Continuation in a with nearest-neighbour matching (threshold 0.3) gives the trails.

Outputs (next to this script): hurwitz_zeros.mp4, hurwitz_zeros.gif,
hurwitz_zeros_still.png, hurwitz_zeros_tracks.csv

Usage:  python3 hurwitz_zeros.py [--frames DIR] [--keep-frames] [--no-mp4]
"""
import argparse, csv, os, shutil, subprocess, sys, time
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.colors as mcolors
from matplotlib.collections import LineCollection
import matplotlib.patheffects as pe

mp.mp.dps = 30
HERE = os.path.dirname(os.path.abspath(__file__))
WIN_RE, WIN_IM = (-4.6, 1.6), (-30.0, 30.0)      # displayed window
DET_RE, DET_IM = (-2.0, 3.6), 40.0               # zero-detection window (wider)
AK = [mp.mpf(1)/2 + mp.mpf(k)/160 for k in range(81)]   # a = 0.5 ... 1.0

# ---------------------------------------------------------------- evaluation
_BER = [mp.bernoulli(2*k)/mp.factorial(2*k) for k in range(1, 26)]

def hurwitz(s, a, N=None, M=25, deriv=False, scale=False):
    """zeta(s,a) (and d/ds) by Euler-Maclaurin:
       sum_{n<N} (n+a)^-s + x^(1-s)/(s-1) + x^-s/2
         + sum_{k=1..M} B_2k/(2k)! (s)_{2k-1} x^(-s-2k+1),  x = N+a,
    (s)_{2k-1} = s(s+1)...(s+2k-2).  `scale' returns sum of |terms| for a
    residual test that stays meaningful when the terms cancel to a small total."""
    s, a = mp.mpc(s), mp.mpc(a)
    if N is None:
        N = max(25, int(abs(float(mp.im(s)))/(2*np.pi)) + 25)
    tot = mp.mpc(0); dtot = mp.mpc(0); tabs = mp.mpf(0)
    for n in range(N):
        w = n + a; lw = mp.log(w); e = mp.exp(-s*lw)
        tot += e; tabs += abs(e)
        if deriv: dtot -= lw*e
    x = N + a; lx = mp.log(x)
    p = mp.exp((1-s)*lx)/(s-1); tot += p; tabs += abs(p)
    if deriv: dtot += -lx*p - p/(s-1)
    q = mp.exp(-s*lx)/2;       tot += q; tabs += abs(q)
    if deriv: dtot += -lx*q
    ris, dris, xp = s, mp.mpc(1), mp.exp((-s-1)*lx)
    for k in range(1, M+1):
        c = _BER[k-1]
        if deriv: dtot += c*xp*(dris - lx*ris)
        t = c*ris*xp; tot += t; tabs += abs(t)
        p1, p2 = s+2*k-1, s+2*k
        dris = dris*p1*p2 + ris*(p1+p2); ris = ris*p1*p2
        xp = xp/x**2
    out = (tot, dtot) if deriv else tot
    return (out, tabs) if scale else out

def hurwitz_fe(s, a, M=800):
    """Independent value for Re s < 0: Hurwitz functional equation + polylog series."""
    s, a = mp.mpc(s), mp.mpc(a); w = 1-s; z = mp.expjpi(2*a)
    L1 = sum(z**n/mp.power(n, w) for n in range(1, M+1))
    L2 = sum((1/z)**n/mp.power(n, w) for n in range(1, M+1))
    return mp.gamma(w)/(2*mp.pi)**w*(mp.exp(-mp.j*mp.pi*w/2)*L1 + mp.exp(mp.j*mp.pi*w/2)*L2)

_BERF = np.array([float(b) for b in _BER])
def hurwitz_np(S, a, N=46, M=25, deriv=True):
    """Vectorised Euler-Maclaurin for arrays of s (complex128)."""
    S = np.asarray(S, dtype=complex); tot = np.zeros_like(S); dt = np.zeros_like(S)
    for n in range(N):
        lw = np.log(n+a); e = np.exp(-S*lw); tot += e
        if deriv: dt -= lw*e
    x = N+a; lx = np.log(x)
    p = np.exp((1-S)*lx)/(S-1); tot += p
    if deriv: dt += -lx*p - p/(S-1)
    q = np.exp(-S*lx)/2; tot += q
    if deriv: dt += -lx*q
    ris = S.copy(); dris = np.ones_like(S); xp = np.exp((-S-1)*lx)
    for k in range(1, M+1):
        if deriv: dt += _BERF[k-1]*xp*(dris - lx*ris)
        tot += _BERF[k-1]*ris*xp
        p1, p2 = S+2*k-1, S+2*k
        dris = dris*p1*p2 + ris*(p1+p2); ris = ris*p1*p2
        xp = xp/x**2
    return (tot, dt) if deriv else tot

# ---------------------------------------------------------------- zeros
def polish(s0, a, it=60):
    """Newton in mpmath; returns the root or None."""
    s = mp.mpc(s0); a = mp.mpf(a)
    for _ in range(it):
        f, d = hurwitz(s, a, deriv=True)
        if d == 0: return None
        st = f/d; s -= st
        if abs(st) < mp.mpf('1e-22'): break
    (f, _), sc = hurwitz(s, a, deriv=True, scale=True)
    return s if abs(f) <= mp.mpf('1e-16')*sc else None

def real_zeros(a, lo=-14, hi=1.3, n=341):
    """Zeros on the real axis by sign scan + Newton."""
    xs = [lo + (hi-lo)*k/(n-1) for k in range(n)]
    vals = [None if abs(x-1) < 1e-6 else hurwitz(mp.mpf(x), a).real for x in xs]
    out = []
    for k in range(n-1):
        if vals[k] is None or vals[k+1] is None: continue
        if vals[k] == 0 or vals[k]*vals[k+1] < 0:
            z = polish(mp.mpf(xs[k]), a)
            if z is not None and abs(mp.im(z)) < 1e-10:
                r = mp.re(z)
                if all(abs(r-w) > 1e-10 for w in out): out.append(r)
    return out

def complex_zeros(a, nsig=40, nt=180, iters=50):
    """All zeros with Re s > -2 in the detection window: Newton from a seed grid."""
    sig = np.linspace(DET_RE[0], DET_RE[1], nsig)
    tt = np.linspace(-DET_IM, DET_IM, nt)
    S = (sig[None, :] + 1j*tt[:, None]).ravel()
    with np.errstate(all='ignore'):
        for _ in range(iters):
            f, d = hurwitz_np(S, float(a))
            S = S - f/np.where(np.abs(d) < 1e-300, 1, d)
            S = np.where(np.isfinite(S), S, np.nan)
            if np.nanmax(np.abs(f/np.where(np.abs(d) < 1e-300, 1, d))) < 1e-13: break
        f, _ = hurwitz_np(S, float(a))
    cand = sorted(set((round(z.real, 7), round(z.imag, 7))
                      for z in S[np.isfinite(S) & (np.abs(f) < 1e-7)]))
    out = []
    for (r, i) in cand:
        z = polish(mp.mpc(r, i), a)
        if z is None: continue
        if not (DET_RE[0]-0.5 <= mp.re(z) <= DET_RE[1]+0.5 and abs(mp.im(z)) <= DET_IM+2): continue
        if all(abs(z-w) > 1e-9 for w in out): out.append(z)
    return out

def zeros_at(a):
    zs = [mp.mpc(z) for z in real_zeros(a)] + complex_zeros(a)
    out = []
    for z in zs:                       # dedupe real/complex overlap
        if all(abs(z-w) > 1e-9 for w in out): out.append(z)
    return out

def winding_zeros(a, re, im, ns=61, nt=241, N=46):
    """Independent count of zeros in the box [re]x[im] (argument principle, numpy).
    Cells are centred on the grid nodes, so no grid corner sits on a zero or pole
    except by accident; the pole at s=1 is strictly inside one cell and is added back."""
    ds, dt = (re[1]-re[0])/ns, (im[1]-im[0])/nt
    sig = np.linspace(re[0]-ds/2, re[1]+ds/2, ns+1)
    tt = np.linspace(im[0]-dt/2, im[1]+dt/2, nt+1)
    Z = hurwitz_np(sig[None, :]+1j*tt[:, None], float(a), N=N, deriv=False)
    A, B, C, D = Z[:-1, :-1], Z[:-1, 1:], Z[1:, 1:], Z[1:, :-1]
    w = np.angle(B/A)+np.angle(C/B)+np.angle(D/C)+np.angle(A/D)
    n = int(round(np.rint(w/(2*np.pi)).sum()))
    pole = (sig[0] < 1 < sig[-1]) and (tt[0] < 0 < tt[-1])     # s=1 inside the box?
    return n + (1 if pole else 0)

# ---------------------------------------------------------------- rendering
def domain_color(Z, sat=0.34, lo=0.74, hi=0.99):
    a = np.abs(Z); h = (np.angle(Z) % (2*np.pi))/(2*np.pi)
    u = np.clip(0.5 + np.arctan(np.log(a+1e-14))/np.pi, 0, 1)
    return mcolors.hsv_to_rgb(np.stack([h, np.full_like(h, sat), lo+(hi-lo)*u], -1))

def phase_bg(a, nx=300, ny=800):
    sig = np.linspace(WIN_RE[0], WIN_RE[1], nx)
    tt = np.linspace(WIN_IM[0], WIN_IM[1], ny)
    return domain_color(hurwitz_np(sig[None, :]+1j*tt[:, None], float(a), deriv=False))

def track(frames, thresh=0.30):
    """Nearest-neighbour identity tracking across frames."""
    tracks, active = [], []
    for k, (a, zs) in enumerate(frames):
        assigned, taken, newact = set(), set(), []
        if active and len(zs):
            last = np.array([tracks[i]["pts"][-1][1] for i in active])
            D = np.abs(zs[:, None]-last[None, :])
            for d, i, j in sorted((float(D[i, j]), i, j)
                                  for i in range(D.shape[0]) for j in range(D.shape[1])):
                if d > thresh: break
                if i in assigned or j in taken: continue
                assigned.add(i); taken.add(j)
                tracks[active[j]]["pts"].append((k, zs[i])); newact.append(active[j])
        for i in range(len(zs)):
            if i not in assigned:
                tracks.append({"pts": [(k, zs[i])]}); newact.append(len(tracks)-1)
        active = newact
    return tracks

def draw_frame(a, live, tracks, k, tail=24):
    """live = [(track index, zero), ...]; colours run with the height at a = 1/2."""
    fig, ax = plt.subplots(figsize=(4.6, 10.0), dpi=110)
    fig.subplots_adjust(left=0.105, right=0.975, bottom=0.035, top=0.985)
    ax.imshow(phase_bg(a), origin="lower", extent=[*WIN_RE, *WIN_IM],
              aspect="auto", interpolation="bilinear")
    ax.axvline(0.5, color="w", lw=1.0, ls=(0, (5, 4)), alpha=0.95)
    ax.axvline(1.0, color="w", lw=0.55, ls=(0, (1, 2)), alpha=0.55)
    ax.axhline(0.0, color="w", lw=0.45, alpha=0.45)
    segs, cols = [], []                                     # fading trails
    for ti, tr in enumerate(tracks):
        pts = [p for p in tr["pts"] if k-tail <= p[0] <= k]
        if len(pts) < 2: continue
        P = np.array([[z.real, z.imag] for _, z in pts]); idx = np.array([p[0] for p in pts])
        col = COL[ti]
        for j in range(1, len(P)):
            al = min(1.0, max(0.0, (idx[j]-(k-tail))/tail))**1.8
            segs.append([P[j-1], P[j]]); cols.append((col[0], col[1], col[2], 0.9*al))
    if segs:
        ax.add_collection(LineCollection(segs, colors=cols, linewidths=2.0,
                                         capstyle="round", zorder=5))
    n_in = 0
    for ti, z in live:
        rx, iy = float(z.real), float(z.imag)
        inside = (WIN_RE[0] <= rx <= WIN_RE[1] and abs(iy) <= WIN_IM[1])
        n_in += inside
        ax.plot([rx], [iy], "o", ms=6.6, mfc=COL[ti], mec="white", mew=0.9, zorder=7)
    ax.text(0.025, 0.988, r"$a$ = %.4f" % float(a), transform=ax.transAxes, va="top",
            ha="left", fontsize=15, bbox=dict(fc="w", ec="none", alpha=0.85, pad=3.0), zorder=9)
    ax.text(0.025, 0.930, "colour = height at $a=1/2$", transform=ax.transAxes, va="top",
            ha="left", fontsize=7.5, color="0.25",
            bbox=dict(fc="w", ec="none", alpha=0.7, pad=1.5), zorder=9)
    ax.text(0.025, 0.006, "zeros in view: %d" % int(n_in), transform=ax.transAxes,
            va="bottom", ha="left", fontsize=9,
            bbox=dict(fc="w", ec="none", alpha=0.75, pad=2.0), zorder=9)
    ax.set_xlim(*WIN_RE); ax.set_ylim(*WIN_IM)
    ax.set_xlabel(r"$\mathrm{Re}\,s$", fontsize=10, labelpad=1)
    ax.set_ylabel(r"$\mathrm{Im}\,s$", fontsize=10, labelpad=1)
    ax.tick_params(labelsize=8.5, length=3)
    return fig

def still_panel(a, live):
    fig, ax = plt.subplots(figsize=(2.15, 7.4), dpi=120)
    fig.subplots_adjust(left=0.10, right=0.985, bottom=0.045, top=0.965)
    ax.imshow(phase_bg(a, 200, 700), origin="lower", extent=[*WIN_RE, *WIN_IM],
              aspect="auto", interpolation="bilinear")
    ax.axvline(0.5, color="w", lw=0.8, ls=(0, (5, 4)), alpha=0.9)
    ax.axvline(1.0, color="w", lw=0.5, ls=(0, (1, 2)), alpha=0.5)
    ax.axhline(0.0, color="w", lw=0.4, alpha=0.4)
    for ti, z in live:
        if WIN_RE[0]-0.1 <= z.real <= WIN_RE[1]+0.1 and abs(z.imag) <= WIN_IM[1]+0.3:
            ax.plot([z.real], [z.imag], "o", ms=4.6, mfc=COL[ti], mec="white", mew=0.6, zorder=7)
    ax.set_xlim(*WIN_RE); ax.set_ylim(*WIN_IM)
    ax.set_title(r"$a=%.3f$" % float(a), fontsize=9, pad=3)
    ax.tick_params(labelsize=7, length=2.5)
    if float(a) > 0.51: ax.set_yticks([])
    return fig

# ---------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--frames", default=".hz_frames")
    ap.add_argument("--keep-frames", action="store_true")
    ap.add_argument("--no-mp4", action="store_true")
    ap.add_argument("--stride", type=int, default=1, help="subsample the a-grid (testing)")
    ap.add_argument("--cache", default=None, help="npz of a precomputed 81-frame zero table (speed)")
    args = ap.parse_args()

    # ---- 0. engine check
    pts = [(mp.mpc(0.3, 12.7), mp.mpf('0.71')), (mp.mpc(-2.4, 6.1), mp.mpf('0.93')),
           (mp.mpc(1.4, -20.2), mp.mpf('0.57')), (mp.mpc(0.9, 33.3), mp.mpf('0.88')),
           (mp.mpf(2.5), mp.mpf('0.66')), (mp.mpc(-0.4, 0.9), mp.mpf('0.52'))]
    e1 = max(abs(hurwitz(s, a)-mp.zeta(s, a))/abs(mp.zeta(s, a)) for s, a in pts)
    pts2 = [mp.mpc(-4.4, 6.1), mp.mpc(-7.3, 11.2), mp.mpc(-5.1, -3.4)]
    e2 = max(abs(hurwitz(s, mp.mpf('0.83'))-hurwitz_fe(s, mp.mpf('0.83'))) /
             abs(hurwitz(s, mp.mpf('0.83'))) for s in pts2)
    print("[check] Euler-Maclaurin vs mpmath.zeta (Re s > 0):  max rel dev %.1e" % float(e1))
    print("[check] Euler-Maclaurin vs Hurwitz functional eq (Re s < 0): max rel dev %.1e" % float(e2))

    # ---- 1. zeros
    ak = AK[::args.stride]
    frames, t0 = [], time.time()
    cache = None
    if args.cache and os.path.exists(args.cache):
        d = np.load(args.cache, allow_pickle=True)
        ca = [mp.mpf(float(x)) for x in d["a"]]
        if len(ca) == len(ak) and max(abs(float(x-y)) for x, y in zip(ca, ak)) < 1e-12:
            cache = d
            print("[info] zero table loaded from %s" % args.cache)
    for k, a in enumerate(ak):
        if cache is not None:
            zs = [complex(z) for z in cache["zeros"][k]]
            frames.append((a, np.array(zs)))
            continue
        zs = zeros_at(a)
        frames.append((a, np.array([complex(z) for z in zs])))
        if k % 10 == 0:
            print("  frame %2d/%d  a=%.4f  zeros=%3d  (%.1fs)"
                  % (k, len(ak)-1, float(a), len(zs), time.time()-t0), flush=True)

    if cache is None and args.cache:
        a_arr = np.array([float(x) for x in ak])
        z_arr = np.empty(len(frames), dtype=object)
        for i, (x, zs) in enumerate(frames): z_arr[i] = zs
        np.savez(args.cache, a=a_arr, zeros=z_arr)

    # ---- 2. completeness check against the argument principle
    BOX = (-1.6, 3.2, 38.0)          # -1.6 <= Re s <= 3.2, |Im s| <= 38
    def clearance(zs):               # distance of the nearest zero to the box boundary
        d = []
        for z in zs:
            if abs(z.real) < 4 and abs(z.imag) < 42:
                d.append(min(abs(z.real-BOX[0]), abs(z.real-BOX[1]), abs(abs(z.imag)-BOX[2])))
        return min(d) if d else 9.0
    print("[check] zeros in the box  %.1f<Re s<%.1f, |Im s|<%.0f:" % BOX)
    n = len(frames)
    cand = [max(range(j*n//6, max(j*n//6+1, (j+1)*n//6)), key=lambda k: clearance(frames[k][1]))
            for j in range(6)]                      # best clearance in each sixth of the a-range
    for k in cand:
        a, zs = frames[k]
        n_new = sum(1 for z in zs if BOX[0] < z.real < BOX[1] and abs(z.imag) < BOX[2])
        n_wind = winding_zeros(a, BOX[0:2], (-BOX[2], BOX[2]))
        print("   a=%.5f   Newton %2d   argument principle %2d   %s  (clearance %.2f)"
              % (float(a), n_new, n_wind, "ok" if n_new == n_wind else "MISMATCH", clearance(zs)))

    # ---- 3. endpoint check at a = 1 against the tabulated zeros of zeta
    zs1 = sorted([z for z in frames[-1][1] if abs(z.imag) > 1e-9 and abs(z.imag) < 38],
                 key=lambda z: abs(z.imag))
    pos = [z for z in zs1 if z.imag > 0]
    dev = 0.0
    for j, z in enumerate(pos):
        dev = max(dev, abs(complex(z) - mp.zetazero(j+1)))
    print("[check] a=1: %d zeros with 0<Im s<38; max |s - zetazero(n)| = %.1e"
          % (len(pos), float(dev)))

    # ---- 3b. spot check every quoted zero against mpmath's independent Hurwitz zeta
    worst, where, nchk = 0.0, None, 0
    for k in range(0, len(frames), 10):
        a_k, zs_k = frames[k]
        for z in zs_k[::3]:
            if abs(z.imag) < 1e-9: continue
            v = abs(mp.zeta(mp.mpc(float(z.real), float(z.imag)), float(a_k)))
            nchk += 1
            if v > worst: worst, where = v, (float(a_k), z)
    print("[check] %d zeros re-evaluated with mpmath's Hurwitz zeta: worst |zeta| = %.1e (a=%.4f)"
          % (nchk, float(worst), where[0]))

    # ---- 4. tracks, frames, movie
    tracks = track(frames)
    print("[info] %d frames, %d tracks, longest track %d frames"
          % (len(frames), len(tracks), max(len(t["pts"]) for t in tracks)))
    global COL
    order = sorted(range(len(tracks)),
                   key=lambda i: (float(mp.im(tracks[i]["pts"][0][1])), float(mp.re(tracks[i]["pts"][0][1]))))
    scale = np.linspace(0.03, 0.97, len(tracks))
    COL = [None]*len(tracks)
    for r, i in enumerate(order): COL[i] = plt.cm.turbo(scale[r])
    byframe = [[] for _ in frames]
    for i, tr in enumerate(tracks):
        for kk, z in tr["pts"]: byframe[kk].append((i, z))
    os.makedirs(args.frames, exist_ok=True)
    for k, (a, zs) in enumerate(frames):
        fig = draw_frame(a, byframe[k], tracks, k)
        fig.savefig(os.path.join(args.frames, "f%03d.png" % k))
        plt.close(fig)
    print("[info] frames rendered")

    mp4 = os.path.join(HERE, "hurwitz_zeros.mp4")
    if not args.no_mp4 and shutil.which("ffmpeg"):
        subprocess.run(["ffmpeg", "-y", "-loglevel", "error", "-framerate", "12",
                        "-i", os.path.join(args.frames, "f%03d.png"), "-c:v", "libx264",
                        "-crf", "19", "-vf", "scale=trunc(iw/2)*2:trunc(ih/2)*2", "-pix_fmt", "yuv420p", mp4], check=True)
        print("[info] wrote", mp4)
    from PIL import Image
    ims = [Image.open(os.path.join(args.frames, "f%03d.png" % k)).convert("RGB")
           .resize((392, 852), Image.LANCZOS).quantize(colors=64, method=Image.MEDIANCUT)
           for k in range(len(frames))]
    gif = os.path.join(HERE, "hurwitz_zeros.gif")
    ims[0].save(gif, save_all=True, append_images=ims[1:], duration=80, loop=0, optimize=True)
    print("[info] wrote", gif, "%.1f MB" % (os.path.getsize(gif)/1e6))

    # ---- 5. still and csv
    fig, axs = plt.subplots(1, 4, figsize=(8.4, 7.4), dpi=120)
    for ax, k in zip(axs, [int(round(x*(len(frames)-1)/3)) for x in range(4)]):
        a, zs = frames[k]
        f2 = still_panel(a, byframe[k])
        f2.canvas.draw()
        img = np.asarray(f2.canvas.buffer_rgba())[:, :, :3]
        ax.imshow(img); ax.axis("off"); plt.close(f2)
    fig.subplots_adjust(left=0.005, right=0.995, bottom=0.005, top=0.97, wspace=0.03)
    ks = [int(round(x*(len(frames)-1)/3)) for x in range(4)]
    fig.suptitle("zeros of zeta(s,a) at a = " + ", ".join("%.2f" % float(frames[k][0]) for k in ks), fontsize=10)
    fig.savefig(os.path.join(HERE, "hurwitz_zeros_still.png")); plt.close(fig)
    print("[info] wrote still")

    with open(os.path.join(HERE, "hurwitz_zeros_tracks.csv"), "w", newline="") as fh:
        w = csv.writer(fh); w.writerow(["track", "frame", "a", "Re s", "Im s"])
        for i, tr in enumerate(tracks):
            for k, z in tr["pts"]:
                w.writerow([i, k, "%.6f" % float(frames[k][0]), "%.15g" % z.real, "%.15g" % z.imag])
    print("[info] wrote tracks csv")
    if not args.keep_frames: shutil.rmtree(args.frames, ignore_errors=True)

    # ---- 6. numbers for the note
    print("\n[summary]")
    for k in sorted(set(int(round(x*(len(frames)-1)/5)) for x in range(6))):
        a, zs = frames[k]
        ins = [z for z in zs if WIN_RE[0] <= z.real <= WIN_RE[1] and abs(z.imag) <= 30]
        re_max = max([z.real for z in ins], default=float("nan"))
        print("  a=%.4f: %2d zeros in the displayed window, max Re s = %+.4f"
              % (float(a), len(ins), re_max))

if __name__ == "__main__":
    main()
