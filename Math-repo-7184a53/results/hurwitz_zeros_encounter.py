#!/usr/bin/env python3
"""
Zoom on the closest encounter of two zeros: Im s ~ 152, a ~ 0.56875.

Two zeros of zeta(s,a) approach each other, come within d = 0.1644, and separate
again — they do not collide (a collision would need a double zero, and |zeta_s| stays
away from 0).  This script continues the two branches on a fine a-grid, writes the
trajectories and the separation d(a), and renders a zoomed animation with a
separation plot and a locator map.

Outputs: hurwitz_zeros_encounter.mp4, .gif, .png, .csv
Usage:   python3 hurwitz_zeros_encounter.py [--frames DIR] [--keep-frames]
"""
import argparse, csv, os, shutil, subprocess, sys
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import hurwitz_zeros as H

mp.mp.dps = 30

A_LO, A_HI, NFR = mp.mpf('0.5600'), mp.mpf('0.5775'), 161
A_C = mp.mpf('0.56875')                       # the meeting
ZA = mp.mpc('0.445726407371314', '152.093262292847')   # branch A at A_C
ZB = mp.mpc('0.610122141283', '152.089')               # branch B at A_C
RE = (-0.02, 1.05)
IM = (150.70, 153.55)

def polish(s, a, it=40):
    for _ in range(it):
        f, d = H.hurwitz(s, a, deriv=True)
        if d == 0: return None
        st = f/d; s -= st
        if abs(st) < mp.mpf('1e-24'): break
    (f, _), sc = H.hurwitz(s, a, deriv=True, scale=True)
    return s if abs(f) <= mp.mpf('1e-18')*sc else None

def walk(z, a_from, a_to, n, nsub=4):
    """Continue one zero from a_from to a_to in n frames, nsub Newton steps each."""
    out = [z]
    for j in range(1, n+1):
        a0 = a_from + (a_to-a_from)*mp.mpf(j-1)/n
        a1 = a_from + (a_to-a_from)*mp.mpf(j)/n
        w = out[-1]
        for k in range(1, nsub+1):
            w = polish(w, a0 + (a1-a0)*mp.mpf(k)/nsub)
            if w is None: break
        out.append(w)
    return out

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--frames", default=".hz_enc")
    ap.add_argument("--keep-frames", action="store_true")
    args = ap.parse_args()

    ak = [A_LO + (A_HI-A_LO)*mp.mpf(j)/NFR for j in range(NFR+1)]
    # seeds at A_LO by continuing the two branches backwards from the meeting
    sa = polish(ZA, A_LO); sb = polish(ZB, A_LO)
    A = walk(sa, A_LO, A_HI, NFR)
    B = walk(sb, A_LO, A_HI, NFR)
    bad = [j for j, (x, y) in enumerate(zip(A, B)) if x is None or y is None]
    if bad:
        print("[warn] lost the branch at frames", bad[:5]); return 1
    d = [abs(x-y) for x, y in zip(A, B)]
    kmin = int(np.argmin([float(v) for v in d]))
    print("[info] %d frames over a in [%.4f, %.4f]" % (NFR+1, float(A_LO), float(A_HI)))
    print("[info] minimum separation d = %.6f at a = %.6f (frame %d), s = %.4f + %.4f i"
          % (float(d[kmin]), float(ak[kmin]), kmin, float(mp.re((A[kmin]+B[kmin])/2)),
             float(mp.im((A[kmin]+B[kmin])/2))))
    # refine the minimum: golden-section on a, continuing the two zeros from the grid
    lo, hi = ak[max(0, kmin-1)], ak[min(len(ak)-1, kmin+1)]
    def d_at(a):
        x = polish(A[kmin], a); y = polish(B[kmin], a)
        return abs(x-y) if (x is not None and y is not None) else mp.inf
    g = (mp.sqrt(5)-1)/2
    x1, x2 = hi-g*(hi-lo), lo+g*(hi-lo)
    f1, f2 = d_at(x1), d_at(x2)
    for _ in range(45):
        if f1 < f2:
            hi, x2, f2 = x2, x1, f1; x1 = hi-g*(hi-lo); f1 = d_at(x1)
        else:
            lo, x1, f1 = x1, x2, f2; x2 = lo+g*(hi-lo); f2 = d_at(x2)
    a_ref, d_ref = (lo+hi)/2, d_at((lo+hi)/2)
    zA, zB = polish(A[kmin], a_ref), polish(B[kmin], a_ref)
    print("[info] refined minimum: d = %.6f at a = %.7f, s = %.5f + %.5f i"
          % (float(d_ref), float(a_ref), float(mp.re((zA+zB)/2)), float(mp.im((zA+zB)/2))))
    kmin_true = min(range(len(ak)), key=lambda j: abs(float(ak[j]-a_ref)))
    ak[kmin_true], A[kmin_true], B[kmin_true] = a_ref, zA, zB
    d[kmin_true] = d_ref
    print("[info] nearest frame to the minimum: %d" % kmin_true)
    vA = V(zA, a_ref); vB = V(zB, a_ref)
    print("[info] speeds at the minimum: |v| = %.1f and %.1f" % (float(abs(vA)), float(abs(vB))))
    # speed at every frame, for the readout
    VA = [float(abs(V(z, a))) if z is not None else 0.0 for z, a in zip(A, ak)]
    VB = [float(abs(V(z, a))) if z is not None else 0.0 for z, a in zip(B, ak)]

    # colours as in the tower: from the height at a = 1/2
    cA = plt.cm.turbo(0.12); cB = plt.cm.turbo(0.86)      # blue / red, as distinct as possible

    with open(os.path.join(HERE, "hurwitz_zeros_encounter.csv"), "w", newline="") as fh:
        w = csv.writer(fh); w.writerow(["frame", "a", "Re A", "Im A", "Re B", "Im B", "d"])
        for j in range(NFR+1):
            w.writerow([j, "%.8f" % float(ak[j]), "%.12g" % float(mp.re(A[j])), "%.12g" % float(mp.im(A[j])),
                        "%.12g" % float(mp.re(B[j])), "%.12g" % float(mp.im(B[j])), "%.6f" % float(d[j])])
    print("[info] wrote hurwitz_zeros_encounter.csv")

    DD = np.array([float(x) for x in d]); AA = np.array([float(x) for x in ak])
    TA = np.array([[float(mp.re(z)), float(mp.im(z))] for z in A])
    TB = np.array([[float(mp.re(z)), float(mp.im(z))] for z in B])
    tail = 40

    def frame(j):
        fig = plt.figure(figsize=(9.2, 12.4), dpi=110)
        gs = fig.add_gridspec(2, 2, width_ratios=[1.55, 1.0], height_ratios=[1.0, 0.62],
                              left=0.085, right=0.975, top=0.93, bottom=0.09, wspace=0.22, hspace=0.30)
        ax = fig.add_subplot(gs[:, 0]); axd = fig.add_subplot(gs[0, 1]); axm = fig.add_subplot(gs[1, 1])
        ax.set_facecolor('#fbfaf7')
        for arr, col, name in ((TA, cA, 'A'), (TB, cB, 'B')):
            lo = max(0, j-tail)
            segs = [[arr[k], arr[k+1]] for k in range(lo, j)]
            cols = [(col[0], col[1], col[2], 0.85*(0.25+0.75*(k-lo+1)/(j-lo+1))**1.5)
                    for k in range(lo, j)]
            if segs: ax.add_collection(LineCollection(segs, colors=cols, linewidths=2.2, capstyle='round', zorder=4))
        ax.plot(*TA[j], 'o', ms=13, mfc=cA, mec='white', mew=1.6, zorder=6)
        ax.plot(*TB[j], 'o', ms=13, mfc=cB, mec='white', mew=1.6, zorder=6)
        ax.plot([TA[j, 0], TB[j, 0]], [TA[j, 1], TB[j, 1]], color='k', lw=0.8, ls=(0, (3, 3)), zorder=5)
        ax.text(TA[j, 0]-0.05, TA[j, 1]+0.14, 'A', ha='right', fontsize=11, color='0.15')
        ax.text(TB[j, 0]-0.05, TB[j, 1]+0.14, 'B', ha='right', fontsize=11, color='0.15')
        ax.text(0.03, 0.965, r"$a$ = %.5f" % float(ak[j]), transform=ax.transAxes, va='top', fontsize=13,
                bbox=dict(fc='w', ec='0.75', alpha=0.92, pad=3))
        ax.text(0.03, 0.045, "$d$ = %.4f\n$|v_A|$ = %.0f, $|v_B|$ = %.0f" % (DD[j], VA[j], VB[j]),
                transform=ax.transAxes, va='bottom', fontsize=10,
                bbox=dict(fc='w', ec='0.75', alpha=0.92, pad=3))
        ax.set_xlim(*RE); ax.set_ylim(*IM)
        ax.set_xlabel(r"$\mathrm{Re}\,s$"); ax.set_ylabel(r"$\mathrm{Im}\,s$")
        ax.set_title("two zeros pass at $\\mathrm{Im}\\,s\\approx152$  (vertical scale compressed"
                     " $\\approx$%.1f$\\times$)" % 1.68, fontsize=9, pad=6)
        # separation curve
        axd.plot(AA, DD, color='0.25', lw=1.3)
        axd.axvline(float(a_ref), color='tab:red', lw=0.9, ls=(0, (4, 3)))
        axd.plot([float(a_ref)], [float(d_ref)], 'o', ms=5, mfc='tab:red', mec='w', mew=0.8)
        axd.plot([AA[j]], [DD[j]], 'o', ms=8, mfc='w', mec='k', mew=1.4)
        axd.set_xlim(float(A_LO), float(A_HI)); axd.set_ylim(0, max(DD)*1.08)
        axd.set_xticks(np.linspace(float(A_LO), float(A_HI), 4))
        axd.tick_params(labelsize=7); axd.set_xlabel(r"$a$", fontsize=8); axd.set_ylabel(r"$d$", fontsize=8)
        axd.set_title("separation of the pair", fontsize=8.5)
        axd.text(0.03, 0.93, "min $d$ = %.4f at $a$ = %.5f" % (float(d_ref), float(a_ref)),
                 transform=axd.transAxes, va='top', fontsize=7)
        # locator
        axm.set_facecolor('#f2f0ea')
        axm.axvline(0.5, color='0.45', lw=0.7, ls=(0, (4, 3)))
        axm.plot([float(mp.re(z)) for z in (A[j], B[j])], [float(mp.im(z)) for z in (A[j], B[j])],
                 'o', ms=3.5, color='k')
        axm.add_patch(plt.Rectangle((RE[0], IM[0]), RE[1]-RE[0], IM[1]-IM[0],
                                    fill=False, ec='tab:red', lw=1.0))
        axm.set_xlim(-1.2, 1.2); axm.set_ylim(140, 165)
        axm.tick_params(labelsize=7); axm.set_xlabel(r"$\mathrm{Re}\,s$", fontsize=8)
        axm.set_ylabel(r"$\mathrm{Im}\,s$", fontsize=8)
        axm.set_title("where we are", fontsize=8.5)
        return fig

    os.makedirs(args.frames, exist_ok=True)
    for j in range(NFR+1):
        fig = frame(j); fig.savefig(os.path.join(args.frames, "f%03d.png" % j)); plt.close(fig)
        if j % 40 == 0: print("  frame %d/%d" % (j, NFR), flush=True)
    print("[info] frames rendered")

    mp4 = os.path.join(HERE, "hurwitz_zeros_encounter.mp4")
    if shutil.which("ffmpeg"):
        subprocess.run(["ffmpeg","-y","-loglevel","error","-framerate","16",
                        "-i", os.path.join(args.frames,"f%03d.png"), "-c:v","libx264",
                        "-crf","19","-vf","scale=trunc(iw/2)*2:trunc(ih/2)*2","-pix_fmt","yuv420p", mp4], check=True)
        print("[info] wrote", mp4)
    from PIL import Image
    ims = [Image.open(os.path.join(args.frames,"f%03d.png" % j)).convert("RGB").resize((680,550), Image.LANCZOS)
             .quantize(colors=96, method=Image.MEDIANCUT) for j in range(0, NFR+1, 2)]
    gif = os.path.join(HERE, "hurwitz_zeros_encounter.gif")
    ims[0].save(gif, save_all=True, append_images=ims[1:], duration=90, loop=0, optimize=True)
    print("[info] wrote", gif, "%.1f MB" % (os.path.getsize(gif)/1e6))
    ks = (0, max(0, kmin_true-18), kmin_true, min(NFR, kmin_true+22))
    ims4 = [Image.open(os.path.join(args.frames,"f%03d.png" % j)).convert("RGB") for j in ks]
    w4, h4 = ims4[0].size
    still = Image.new("RGB", (2*w4, 2*h4), "white")
    for i, im in enumerate(ims4): still.paste(im, ((i % 2)*w4, (i//2)*h4))
    still.save(os.path.join(HERE, "hurwitz_zeros_encounter.png"))
    print("[info] wrote still", still.size)
    if not args.keep_frames: shutil.rmtree(args.frames, ignore_errors=True)

def V(s, a):
    f, d = H.hurwitz(s, a, deriv=True)
    return s*H.hurwitz(s+1, a)/d

if __name__ == "__main__":
    main()
