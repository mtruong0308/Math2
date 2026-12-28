#!/usr/bin/env python3
"""
A test function with STRADDLING support: both sides of the explicit formula, on one axis.

The psi-form of the explicit formula needs support in u > 0, and for a two-sided test
function its trivial-zero series diverges.  The way through is to split hhat into its
positive- and negative-frequency parts, each of which satisfies a one-sided identity
(the second with the mirrored point set), and add them by linearity:

  sum_rho h(gamma_rho)
     = [h+(-i/2) - sum_{n>=1} h+(i(2n+1/2)) - sum_n (Lambda(n)/sqrt n) hhat+(log n)]
     + [h-(+i/2) - sum_{n>=1} h-(-i(2n+1/2)) - sum_n (Lambda(n)/sqrt n) hhat-(-log n)]

with h+ built from hhat on t>0 and h- from hhat on t<0.  Every piece here converges.
For an even hhat the two brackets are equal and the whole thing is 2*[the positive one].

The animation sweeps the width of an even hhat, and plots the partial sum over zeros
against the prime side computed from this recipe: the two curves meet.

Outputs: hurwitz_zeros_straddle.mp4, .gif, .png, .csv
Usage:   python3 hurwitz_zeros_straddle.py [--frames DIR] [--keep-frames]
"""
import argparse, csv, os, shutil, subprocess, sys
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

trapz = getattr(np, 'trapezoid', None) or np.trapz
HERE = os.path.dirname(os.path.abspath(__file__))
mp.mp.dps = 25

L0, L1 = 0.30, 1.20
NFR = 100
TMAX = 200.0

_cache = os.path.join(HERE, ".pulse_gammas.npy")
gammas_all = np.load(_cache) if os.path.exists(_cache) else np.array(
    [float(mp.im(mp.zetazero(k))) for k in range(1, 900)])
if not os.path.exists(_cache): np.save(_cache, gammas_all)
gammas = gammas_all[gammas_all <= TMAX]
print("[info] %d zeros with gamma <= %g" % (len(gammas), TMAX))

def bump(t, L):
    x = np.asarray(t, float)/L
    return np.where(np.abs(x) < 1, np.exp(-1/np.maximum(1-x**2, 1e-12)), 0.0)

def Lam(n):
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23):
        if n % p == 0:
            m = n
            while m % p == 0: m //= p
            return np.log(p) if m == 1 else 0.0
    return 0.0

def build(L, shift=0.0):
    """hhat(t) = t^2 * bump(t,L): even, straddling, and vanishing quadratically at t=0 --
    the vanishing is what makes the one-sided pieces' trivial-zero sums converge."""
    t = np.linspace(0, L, 1601)
    hh = (t**2)*bump(t, L)
    def hplus(r):
        r = np.atleast_1d(np.asarray(r, dtype=complex))
        return trapz(hh[None, :]*np.exp(1j*r[:, None]*t[None, :]), t, axis=1)
    pole = hplus(-0.5j)[0].real
    triv = sum(hplus(1j*(2*n+0.5))[0].real for n in range(1, 800))
    prime = sum(Lam(n)/np.sqrt(n)*(np.log(n)**2)*bump(np.log(n), L) for n in range(2, 60))
    P = 2*(pole - triv - prime)             # even hhat: both frequency halves
    return hh, t, hplus, P

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--frames", default=".hz_strad")
    ap.add_argument("--keep-frames", action="store_true")
    args = ap.parse_args()

    Ls = np.linspace(L0, L1, NFR+1)
    data = []
    for L in Ls:
        hh, t, hplus, P = build(L)
        hvals = 2*hplus(gammas).real            # h(gamma) for the even test function
        S = np.cumsum(2*hvals)                  # pairs +-gamma
        rs = np.linspace(0, TMAX, 700)
        hr = 2*hplus(rs).real
        data.append(dict(L=float(L), hh=hh, t=t, P=float(P), S=S, h=hvals, hr=hr, rs=rs))
    print("[info] worst |sum - prime side|: %.2e" % max(abs(d["S"][-1]-d["P"]) for d in data))

    with open(os.path.join(HERE, "hurwitz_zeros_straddle.csv"), "w", newline="") as fh:
        w = csv.writer(fh); w.writerow(["frame", "L", "prime_side", "zero_sum", "residual"])
        for j, d in enumerate(data):
            w.writerow([j, "%.4f" % d["L"], "%.10f" % d["P"], "%.10f" % d["S"][-1],
                        "%.2e" % abs(d["S"][-1]-d["P"])])

    fig = plt.figure(figsize=(10.6, 8.4), dpi=105)
    gs = fig.add_gridspec(2, 2, left=0.075, right=0.98, top=0.90, bottom=0.075,
                          wspace=0.24, hspace=0.36)
    axh = fig.add_subplot(gs[0, 0]); axH = fig.add_subplot(gs[0, 1])
    axS = fig.add_subplot(gs[1, :])
    axS.set_xlabel(r"$T$"); axS.set_title("partial sum over zeros (black) and the prime side (red): they meet",
                                          fontsize=9)
    axh.set_xlabel(r"$t$"); axh.set_title(r"$\hat h=t^2$bump (even, straddling) and $h(r)$", fontsize=9)
    axH.set_xlabel(r"$t$"); axH.set_title(r"$h(1/2+it)$ sampled", fontsize=9)

    def draw(j):
        d = data[j]
        for ax in (axh, axH, axS):
            for art in (list(ax.lines) + list(ax.patches) + list(ax.texts)
                        + list(getattr(ax, 'collections', []))): art.remove()
        axh.plot(d["t"], d["hh"], color='tab:orange', lw=1.6, label=r"$\hat h(t)$")
        axh.plot(-d["t"], d["hh"], color='tab:orange', lw=1.6)
        nn = np.abs(d["hr"]).max()
        axh.plot(d["rs"][:400], d["hr"][:400]/max(nn, 1e-12), color='tab:blue', lw=1.2,
                 label=r"$h(r)$ (normalised)")
        axh.set_xlim(-2.2, 2.2); axh.legend(fontsize=7.5, frameon=False, loc='lower right')
        axh.text(0.02, 0.92, r"$L=%.2f$" % d["L"], transform=axh.transAxes, fontsize=9.5)
        axH.vlines(gammas, 0, d["h"], color='0.55', lw=0.8)
        axH.plot(gammas, d["h"], 'o', ms=2.6, color='tab:purple')
        axH.axhline(0, color='0.65', lw=0.6)
        axH.set_xlim(0, TMAX)
        lim = max(abs(d["h"]).max(), 1e-12)
        axH.set_ylim(-1.15*lim, 1.15*lim)
        axH.text(0.02, 0.92, r"$h(\gamma_\rho)$, signs both ways", transform=axH.transAxes, fontsize=8.5)
        axS.axhline(d["P"], color='tab:red', lw=1.5, ls=(0, (5, 3)))
        axS.plot(gammas, d["S"], color='k', lw=1.2, marker='o', ms=2.4)
        axS.text(0.995, d["P"], "prime side $= %.6f$" % d["P"], color='tab:red', fontsize=8.5,
                 ha='right', va='bottom', transform=axS.get_yaxis_transform())
        axS.text(0.012, 0.08, "sum over %d zeros $= %.6f$  (off by %.1e)"
                 % (len(gammas), d["S"][-1], abs(d["S"][-1]-d["P"])),
                 transform=axS.transAxes, fontsize=8.5)
        axS.set_xlim(0, TMAX)
        lo = min(d["P"], float(d["S"].min())); hi = max(d["P"], float(d["S"].max()))
        pad = 0.15*(hi-lo) + 1e-9
        axS.set_ylim(lo-pad, hi+pad)

    os.makedirs(args.frames, exist_ok=True)
    for j in range(NFR+1):
        draw(j); fig.savefig(os.path.join(args.frames, "f%03d.png" % j))
        if j % 25 == 0: print("  frame %d/%d" % (j, NFR), flush=True)
    print("[info] frames rendered")

    mp4 = os.path.join(HERE, "hurwitz_zeros_straddle.mp4")
    if shutil.which("ffmpeg"):
        subprocess.run(["ffmpeg","-y","-loglevel","error","-framerate","12",
                        "-i", os.path.join(args.frames,"f%03d.png"), "-c:v","libx264",
                        "-crf","19","-vf","scale=trunc(iw/2)*2:trunc(ih/2)*2","-pix_fmt","yuv420p", mp4], check=True)
        print("[info] wrote", mp4)
    from PIL import Image
    ims = [Image.open(os.path.join(args.frames,"f%03d.png" % j)).convert("RGB").resize((880, 700), Image.LANCZOS)
             .quantize(colors=96, method=Image.MEDIANCUT) for j in range(0, NFR+1, 2)]
    gif = os.path.join(HERE, "hurwitz_zeros_straddle.gif")
    ims[0].save(gif, save_all=True, append_images=ims[1:], duration=90, loop=0, optimize=True)
    print("[info] wrote", gif, "%.1f MB" % (os.path.getsize(gif)/1e6))
    for j, name in ((NFR//2, "hurwitz_zeros_straddle.png"), (NFR, "hurwitz_zeros_straddle_end.png")):
        draw(j); fig.savefig(os.path.join(HERE, name))
    print("[info] wrote stills")
    if not args.keep_frames: shutil.rmtree(args.frames, ignore_errors=True)

if __name__ == "__main__":
    main()
