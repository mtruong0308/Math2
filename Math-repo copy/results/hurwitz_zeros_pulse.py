#!/usr/bin/env python3
"""
A rectangular pulse, its transform on the critical line, and the explicit formula.

The test function is a trapezoid: 0 at u = a, ramps up over 12% of the width, flat,
ramps down to 0 at u = b (a rectangular pulse with tapered edges -- the taper is what
makes the transform decay like 1/t^3 instead of 1/t, so the sum over zeros converges
fast enough to watch).

Its transform is computed in closed form:

    W(rho) = int_a^b w(u) e^{rho u} du ,

piecewise analytically with  I0 = int e^{rho u},  I1 = int u e^{rho u}.

The explicit formula (verified independently to 1e-14 for smooth pulses) says

    sum_rho W(rho)/rho = int w e^u - log(2pi) int w - (1/2) int w log(1-e^{-2u})
                          - sum_{p^k} log p * int_{log p^k}^{b} w ,

a number that knows only primes.  The animation sweeps b and shows the partial sum over
zeros converging onto that value.

Outputs: hurwitz_zeros_pulse.mp4, .gif, .png, .csv
Usage:   python3 hurwitz_zeros_pulse.py [--frames DIR] [--keep-frames]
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

A = 0.25                      # left edge
B0, B1 = 0.60, 4.00           # swept right edge
TAPER = 0.12
NFR = 100
TMAX = 300.0

_cache = os.path.join(HERE, ".pulse_gammas.npy")
if os.path.exists(_cache):
    gammas = np.load(_cache)
else:
    gammas = np.array([float(mp.im(mp.zetazero(k))) for k in range(1, 900)])
    np.save(_cache, gammas)
gammas = gammas[gammas <= TMAX]
print("[info] %d zeros with gamma <= %g" % (len(gammas), TMAX))

def wfun(u, a, b):
    h = TAPER*(b-a)
    w = np.zeros_like(u, dtype=float)
    w = np.where((u > a) & (u < a+h), (u-a)/h, w)
    w = np.where((u >= a+h) & (u <= b-h), 1.0, w)
    w = np.where((u > b-h) & (u < b), (b-u)/h, w)
    return w

def I0(p, q, rho):            # int_p^q e^{rho u} du
    return (np.exp(rho*q) - np.exp(rho*p))/rho
def I1(p, q, rho):            # int_p^q u e^{rho u} du
    return (np.exp(rho*q)*(q/rho - 1/rho**2) - np.exp(rho*p)*(p/rho - 1/rho**2))

def W(rho, a, b):
    """transform of the trapezoid, vectorised over rho (complex array)"""
    rho = np.asarray(rho, dtype=complex)
    h = TAPER*(b-a)
    flat = I0(a+h, b-h, rho)
    up   = (I1(a, a+h, rho) - a*I0(a, a+h, rho))/h
    down = (b*I0(b-h, b, rho) - I1(b-h, b, rho))/h
    return flat + up + down

def area_between(lo, b, a):
    """int_{lo}^{b} w du"""
    h = TAPER*(b-a)
    if lo >= b: return 0.0
    if lo <= a: return (b-a) - h          # full area (triangle halves = h)
    # integrate numerically over [lo, b] on a fine grid (cheap, w is piecewise linear)
    u = np.linspace(lo, b, 2001)
    return float(trapz(wfun(u, a, b), u))

def primes_upto(N):
    sieve = np.ones(max(N, 3), dtype=bool); sieve[:2] = False
    for k in range(2, int(N**0.5)+1):
        if sieve[k]: sieve[k*k::k] = False
    return [int(q) for q in np.nonzero(sieve)[0] if q <= N]

def prime_side(a, b):
    u = np.linspace(a, b, 4001)
    w = wfun(u, a, b)
    I1v = float(trapz(w*np.exp(u), u))
    I2v = np.log(2*np.pi)*float(trapz(w, u))
    I3v = 0.5*float(trapz(w*np.log(1-np.exp(-2*u)), u))
    pr = 0.0
    for p in primes_upto(int(np.exp(b)) + 1):
        q = p
        while np.log(q) < b:
            pr += np.log(p)*area_between(max(a, np.log(q)), b, a)
            q *= p
    return I1v - I2v - I3v - pr

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--frames", default=".hz_pulse")
    ap.add_argument("--keep-frames", action="store_true")
    args = ap.parse_args()

    bs = np.linspace(B0, B1, NFR+1)
    ts = np.linspace(0.0, TMAX, 900)
    rhos = 0.5 + 1j*gammas
    data = []
    for j, b in enumerate(bs):
        P = prime_side(A, b)
        Wt = np.abs(W(0.5 + 1j*ts, A, b))
        terms = 2*np.real(W(rhos, A, b)/rhos)
        data.append(dict(b=float(b), P=P, Wt=Wt, S=np.cumsum(terms)))
    resid = [abs(d["S"][-1]-d["P"]) for d in data]
    print("[info] worst |sum(zeros) - prime side| over the sweep: %.2e" % max(resid))
    print("[info] at b = %.2f:  prime side = %.9f,  zero sum = %.9f"
          % (bs[-1], data[-1]["P"], data[-1]["S"][-1]))

    with open(os.path.join(HERE, "hurwitz_zeros_pulse.csv"), "w", newline="") as fh:
        w = csv.writer(fh); w.writerow(["frame", "a", "b", "prime_side", "zero_sum_at_Tmax", "residual"])
        for j, d in enumerate(data):
            w.writerow([j, "%.4f" % A, "%.5f" % d["b"], "%.10f" % d["P"],
                        "%.10f" % d["S"][-1], "%.2e" % abs(d["S"][-1]-d["P"])])

    fig = plt.figure(figsize=(10.6, 9.8), dpi=105)
    gs = fig.add_gridspec(3, 2, left=0.075, right=0.98, top=0.92, bottom=0.065,
                          height_ratios=[1.0, 0.85, 0.7], wspace=0.22, hspace=0.36)
    axw = fig.add_subplot(gs[0, 0]); axW = fig.add_subplot(gs[0, 1])
    axS = fig.add_subplot(gs[1, :]); axR = fig.add_subplot(gs[2, :])
    fig.suptitle("a rectangular pulse, its transform on the critical line, and the explicit formula",
                 fontsize=11)
    axw.set_xlim(0, 2.7); axw.set_ylim(-0.08, 1.35)
    axw.set_xlabel(r"$u=\log x$"); axw.set_title("test function $w$", fontsize=9)
    axW.set_xlim(0, TMAX); axW.set_xlabel(r"$t$")
    axW.set_title("$|W(1/2+it)|$, with the zero ordinates marked", fontsize=9)
    axS.set_xlim(0, TMAX); axS.set_xlabel(r"$T$   (zeros with $\gamma\leq T$)")
    axS.set_title("partial sum over zeros; the dashed line is the prime-side value", fontsize=9)
    axR.set_xlim(0, TMAX); axR.set_yscale('log')
    axR.set_xlabel(r"$T$"); axR.set_ylabel(r"$|S(T)-P|$")
    axR.set_title("distance from the prime-side value, on a log scale", fontsize=9)

    def draw(j):
        d = data[j]
        for ax in (axw, axW, axS, axR):
            for art in (list(ax.lines) + list(ax.patches) + list(ax.texts)
                        + list(getattr(ax, 'collections', []))): art.remove()
        u = np.linspace(0, 2.7, 1200)
        axw.plot(u, wfun(u, A, d["b"]), color='tab:blue', lw=1.6)
        axw.fill_between(u, wfun(u, A, d["b"]), color='tab:blue', alpha=0.18)
        axw.text(0.03, 1.15, r"$a=%.2f,\quad b=%.2f$" % (A, d["b"]), fontsize=9.5)
        axW.plot(ts, np.maximum(d["Wt"], 1e-9), color='tab:blue', lw=1.5)
        for g in gammas:
            axW.axvline(float(g), color='0.75', lw=0.4, alpha=0.6)
        Wz = np.abs(W(rhos, A, d["b"]))
        axW.plot(gammas, np.maximum(Wz, 1e-9), 'o', ms=3.2, mfc='tab:red', mec='w', mew=0.4, zorder=5)
        axW.set_yscale('log')
        axW.set_ylim(1e-4, 2.0*max(1e-9, float(d["Wt"].max())))
        axW.text(0.02, 0.06, "red dots: the values sampled at the zeros",
                 transform=axW.transAxes, fontsize=7.5, color='0.3')
        axS.axhline(d["P"], color='tab:red', lw=1.4, ls=(0, (5, 3)))
        axS.plot(gammas, d["S"], color='k', lw=1.1, marker='o', ms=2.4)
        axS.text(0.995, d["P"], "prime side $= %.6f$" % d["P"], color='tab:red', fontsize=8.5,
                 va='bottom', ha='right', transform=axS.get_yaxis_transform())
        axS.text(0.012, 0.06, "sum over %d zeros $= %.6f$   (off by %.1e)"
                 % (len(gammas), d["S"][-1], abs(d["S"][-1]-d["P"])),
                 transform=axS.transAxes, fontsize=8.5)
        res = np.abs(d["S"] - d["P"])
        axR.plot(gammas, np.maximum(res, 1e-9), color='tab:purple', lw=1.1, marker='o', ms=2.0)
        axR.set_ylim(1e-8, 1.0)
        axR.text(0.012, 0.90, "at this frame: $|S-P|$ ends at %.2e, median %.2e"
                 % (float(res[-1]), float(np.median(res))),
                 transform=axR.transAxes, fontsize=8, va='top')
        lo = min(d["P"], float(d["S"].min())); hi = max(d["P"], float(d["S"].max()))
        pad = 0.18*(hi-lo) + 1e-9
        axS.set_ylim(lo-pad, hi+pad)

    os.makedirs(args.frames, exist_ok=True)
    for j in range(NFR+1):
        draw(j); fig.savefig(os.path.join(args.frames, "f%03d.png" % j))
        if j % 25 == 0: print("  frame %d/%d" % (j, NFR), flush=True)
    print("[info] frames rendered")

    mp4 = os.path.join(HERE, "hurwitz_zeros_pulse.mp4")
    if shutil.which("ffmpeg"):
        subprocess.run(["ffmpeg","-y","-loglevel","error","-framerate","12",
                        "-i", os.path.join(args.frames,"f%03d.png"), "-c:v","libx264",
                        "-crf","19","-vf","scale=trunc(iw/2)*2:trunc(ih/2)*2","-pix_fmt","yuv420p", mp4], check=True)
        print("[info] wrote", mp4)
    from PIL import Image
    ims = [Image.open(os.path.join(args.frames,"f%03d.png" % j)).convert("RGB").resize((860, 600), Image.LANCZOS)
             .quantize(colors=96, method=Image.MEDIANCUT) for j in range(0, NFR+1, 2)]
    gif = os.path.join(HERE, "hurwitz_zeros_pulse.gif")
    ims[0].save(gif, save_all=True, append_images=ims[1:], duration=90, loop=0, optimize=True)
    print("[info] wrote", gif, "%.1f MB" % (os.path.getsize(gif)/1e6))
    for j, name in ((0, "hurwitz_zeros_pulse.png"), (NFR, "hurwitz_zeros_pulse_end.png")):
        draw(j); fig.savefig(os.path.join(HERE, name))
    print("[info] wrote stills")
    if not args.keep_frames: shutil.rmtree(args.frames, ignore_errors=True)

if __name__ == "__main__":
    main()
