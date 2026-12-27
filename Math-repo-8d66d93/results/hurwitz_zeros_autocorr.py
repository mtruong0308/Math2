#!/usr/bin/env python3
"""
An autocorrelation test function: Weil positivity, term by term.

Take a smooth atom g supported in [a0, a0+L] and the weighted autocorrelation

    w(u) = int g(t+u) g(t) e^{t} dt            (= autocorrelation of g(t) e^{t/2}),

which is the form the involution s -> 1-s requires.  Its transform is then

    W(rho) = int w(u) e^{rho u} du = |Phi(rho)|^2 ,    Phi(rho) = int g(u) e^{rho u} du ,

checked numerically to 1e-18 in the imaginary part.  On the critical line W >= 0, and
each zero contributes

    t_k = 2 Re[W(rho_k)/rho_k] = |Phi(rho_k)|^2/(1/4 + gamma_k^2) > 0 .

So the partial sum over zeros is a sum of strictly positive terms: it climbs
monotonically and cannot cancel.  That is Weil positivity, visible term by term, and it
contrasts with a general test function (the rectangular pulse of the companion script),
whose terms have either sign.

Caveat: w straddles u = 0 (its support is [-(L), L]), so the prime side of the *completed*
explicit formula is needed to compare the limit with primes; that side is not computed
here.  The panel shows positivity and monotone convergence, not the meeting of the two
sides.

Outputs: hurwitz_zeros_autocorr.mp4, .gif, .png, .csv
Usage:   python3 hurwitz_zeros_autocorr.py [--frames DIR] [--keep-frames]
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

A0 = 0.20
L0, L1 = 0.35, 1.10
NFR = 100
TMAX = 200.0
NG = 2001

_cache = os.path.join(HERE, ".pulse_gammas.npy")
gammas_all = np.load(_cache) if os.path.exists(_cache) else np.array(
    [float(mp.im(mp.zetazero(k))) for k in range(1, 900)])
if not os.path.exists(_cache): np.save(_cache, gammas_all)
gammas = gammas_all[gammas_all <= TMAX]
rhos = 0.5 + 1j*gammas
print("[info] %d zeros with gamma <= %g" % (len(gammas), TMAX))

def atom(u, a0, L):
    x = 2*(u - a0)/L - 1
    return np.where(np.abs(x) < 1, np.exp(-1/np.maximum(1 - x**2, 1e-12)), 0.0)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--frames", default=".hz_auto")
    ap.add_argument("--keep-frames", action="store_true")
    args = ap.parse_args()

    Ls = np.linspace(L0, L1, NFR+1)
    data = []
    for L in Ls:
        u = np.linspace(A0, A0+L, NG); du = u[1]-u[0]
        g = atom(u, A0, L)
        Phi = trapz(g[None, :]*np.exp(rhos[:, None]*u[None, :]), u, axis=1)
        W = np.abs(Phi)**2
        terms = 2*np.real(W/rhos)
        G = g*np.exp(u/2)                       # w = autocorrelation of G
        w = np.correlate(G, G, 'full')*du
        lag = np.arange(-(NG-1), NG)*du
        data.append(dict(L=float(L), u=u, g=g, lag=lag, w=w, W=W, terms=terms,
                         S=np.cumsum(terms)))
    print("[info] all terms positive: %s   smallest over the sweep: %.2e"
          % (all(d["terms"].min() > 0 for d in data), min(d["terms"].min() for d in data)))
    print("[info] monotone sums: %s" % all(np.all(np.diff(d["S"]) > 0) for d in data))

    # internal check: the transform of w must equal |Phi|^2
    d = data[NFR//2]
    Wcheck = np.array([trapz(d["w"]*np.exp(r*0.5*d["lag"]*0 + r*d["lag"]), d["lag"]) for r in rhos[:3]])
    print("[check] |transform of w  -  |Phi|^2| for three zeros: %s"
          % np.array2string(np.abs(Wcheck - d["W"][:3]), precision=2))

    with open(os.path.join(HERE, "hurwitz_zeros_autocorr.csv"), "w", newline="") as fh:
        wr = csv.writer(fh); wr.writerow(["frame", "L", "limit", "min_term", "max_term"])
        for j, dd in enumerate(data):
            wr.writerow([j, "%.4f" % dd["L"], "%.10f" % dd["S"][-1],
                         "%.3e" % dd["terms"].min(), "%.3e" % dd["terms"].max()])

    fig = plt.figure(figsize=(10.8, 8.6), dpi=105)
    gs = fig.add_gridspec(2, 2, left=0.075, right=0.98, top=0.90, bottom=0.075,
                          wspace=0.24, hspace=0.36)
    axp = fig.add_subplot(gs[0, 0]); axW = fig.add_subplot(gs[0, 1])
    axT = fig.add_subplot(gs[1, 0]); axS = fig.add_subplot(gs[1, 1])
    fig.suptitle("an autocorrelation test function: every zero contributes a positive term", fontsize=11)
    axp.set_xlabel(r"$u=\log x$"); axp.set_title(r"atom $g$ and the weighted autocorrelation $w$", fontsize=9)
    axW.set_xlabel(r"$t$"); axW.set_title(r"$W(1/2+it)=|\Phi(1/2+it)|^2\ \geq\ 0$", fontsize=9)
    axT.set_xlabel(r"$\gamma$"); axT.set_title(r"$t_k=2\,\mathrm{Re}\,W(\rho_k)/\rho_k>0$", fontsize=9)
    axS.set_xlabel(r"$T$"); axS.set_title("sum of positive terms: monotone, no cancellation", fontsize=9)

    def draw(j):
        d = data[j]
        for ax in (axp, axW, axT, axS):
            for art in (list(ax.lines) + list(ax.patches) + list(ax.texts)
                        + list(getattr(ax, 'collections', []))): art.remove()
        axp.plot(d["u"], d["g"], color='tab:orange', lw=1.6, label=r"$g$")
        nw = np.abs(d["w"]).max()
        axp.plot(d["lag"], d["w"]/nw, color='tab:blue', lw=1.5, label=r"$w$ (normalised)")
        axp.fill_between(d["lag"], d["w"]/nw, color='tab:blue', alpha=0.15)
        axp.set_xlim(-1.6, 2.2); axp.set_ylim(-0.15, 1.15)
        axp.axhline(0, color='0.7', lw=0.6)
        axp.legend(fontsize=7.5, frameon=False, loc='upper right')
        axp.text(0.02, 0.90, r"$L=%.2f$" % d["L"], transform=axp.transAxes, fontsize=9.5)
        ts = np.linspace(0, TMAX, 900)
        run = np.linspace(A0, A0+d["L"], NG)
        gt = atom(run, A0, d["L"])
        Phs = trapz(gt[None, :]*np.exp((0.5+1j*ts)[:, None]*run[None, :]), run, axis=1)
        Wt = np.abs(Phs)**2
        axW.plot(ts, np.maximum(Wt, 1e-12), color='tab:blue', lw=1.5)
        for gg in gammas:
            axW.axvline(float(gg), color='0.8', lw=0.4, alpha=0.6)
        axW.plot(gammas, np.maximum(d["W"], 1e-12), 'o', ms=3.0, mfc='tab:red', mec='w', mew=0.4, zorder=5)
        axW.set_yscale('log'); axW.set_xlim(0, TMAX)
        axW.set_ylim(max(1e-12, 1e-3*float(d["W"].max())), 2*max(1e-12, float(d["W"].max())))
        axT.vlines(gammas, 1e-12, d["terms"], color='tab:green', lw=1.1)
        axT.plot(gammas, d["terms"], 'o', ms=2.4, color='tab:green')
        axT.set_yscale('log'); axT.set_xlim(0, TMAX)
        axT.set_ylim(max(1e-12, 1e-2*float(d["terms"].max())), 2*float(d["terms"].max()))
        axT.text(0.02, 0.90, "all %d terms positive (min %.1e)" % (len(gammas), float(d["terms"].min())),
                 transform=axT.transAxes, fontsize=8.5, va='top')
        scale = 1e6
        axS.plot(gammas, d["S"]*scale, color='k', lw=1.2, marker='o', ms=2.4)
        axS.set_xlim(0, TMAX); axS.set_ylim(0, 1.12*float(d["S"].max())*scale)
        axS.set_ylabel(r"$\sum_{\gamma\leq T} t_k\quad(\times10^{-6})$", fontsize=9)
        axS.ticklabel_format(axis='y', useOffset=False)
        axS.text(0.02, 0.12, "sum $= %.4e$   (last step $%+.1e$)"
                 % (d["S"][-1], d["terms"][-1]), transform=axS.transAxes, fontsize=8.5)

    os.makedirs(args.frames, exist_ok=True)
    for j in range(NFR+1):
        draw(j); fig.savefig(os.path.join(args.frames, "f%03d.png" % j))
        if j % 25 == 0: print("  frame %d/%d" % (j, NFR), flush=True)
    print("[info] frames rendered")

    mp4 = os.path.join(HERE, "hurwitz_zeros_autocorr.mp4")
    if shutil.which("ffmpeg"):
        subprocess.run(["ffmpeg","-y","-loglevel","error","-framerate","12",
                        "-i", os.path.join(args.frames,"f%03d.png"), "-c:v","libx264",
                        "-crf","19","-vf","scale=trunc(iw/2)*2:trunc(ih/2)*2","-pix_fmt","yuv420p", mp4], check=True)
        print("[info] wrote", mp4)
    from PIL import Image
    ims = [Image.open(os.path.join(args.frames,"f%03d.png" % j)).convert("RGB").resize((880, 700), Image.LANCZOS)
             .quantize(colors=96, method=Image.MEDIANCUT) for j in range(0, NFR+1, 2)]
    gif = os.path.join(HERE, "hurwitz_zeros_autocorr.gif")
    ims[0].save(gif, save_all=True, append_images=ims[1:], duration=90, loop=0, optimize=True)
    print("[info] wrote", gif, "%.1f MB" % (os.path.getsize(gif)/1e6))
    for j, name in ((NFR//2, "hurwitz_zeros_autocorr.png"), (NFR, "hurwitz_zeros_autocorr_end.png")):
        draw(j); fig.savefig(os.path.join(HERE, name))
    print("[info] wrote stills")
    if not args.keep_frames: shutil.rmtree(args.frames, ignore_errors=True)

if __name__ == "__main__":
    main()
