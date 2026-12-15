#!/usr/bin/env python3
"""
All the close encounters of the tower, side by side.

The closest approaches of two zeros in the window (|Im s| <= 200, a in [1/2, 1]) are
found from hurwitz_zeros_tower.csv, then *continued* outward in a from the frame where
they are closest — every step Newton-seeded from the previous point, so each branch
stays on its own root (a fixed-seed refinement merges the basins and invents a
collision, which is exactly the artefact this avoids).

Every panel has its own zoom window and its own range of a (widened until the pair has
visibly separated), and the animation runs on normalized time, so all pairs reach
their minimum at the middle frame.

Outputs: hurwitz_zeros_encounters.mp4, .gif, .png, .csv
Usage:   python3 hurwitz_zeros_encounters.py [--frames DIR] [--keep-frames]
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

mp.mp.dps = 25
NFR = 120                      # frames per panel
TAIL = 24
DMAX = 0.45                    # animate every pair that comes closer than this
HALF_MAX = mp.mpf('0.05')
STEP = mp.mpf('0.002')

def polish(s, a, it=40):
    for _ in range(it):
        f, d = H.hurwitz(s, a, deriv=True)
        if d == 0: return None
        st = f/d; s -= st
        if abs(st) < mp.mpf('1e-23'): break
    (f, _), sc = H.hurwitz(s, a, deriv=True, scale=True)
    return s if abs(f) <= mp.mpf('1e-16')*sc else None

def vabs(s, a):
    f, d = H.hurwitz(s, a, deriv=True)
    return float(abs(s*H.hurwitz(s+1, a)/d))

def load_tower():
    tr = {}
    with open(os.path.join(HERE, "hurwitz_zeros_tower.csv")) as fh:
        for r in csv.DictReader(fh):
            tr.setdefault(int(r["frame"]), {})[int(r["track"])] = (
                float(r["a"]), complex(float(r["Re s"]), float(r["Im s"])))
    return tr

def find_encounters(tr, dmax=DMAX):
    best = {}
    for k in sorted(tr):
        ids = sorted(tr[k])
        for u in range(len(ids)):
            for v in range(u+1, len(ids)):
                i, j = ids[u], ids[v]
                d = abs(tr[k][i][1]-tr[k][j][1])
                if d < 1.0: best.setdefault((i, j), []).append((k, d))
    rows = sorted((min(seq, key=lambda t: t[1])[1],
                   min(seq, key=lambda t: t[1])[0], pr[0], pr[1]) for pr, seq in best.items())
    keep, used = [], set()
    for d, k, i, j in rows:
        if d > dmax: break
        if i in used or j in used: continue      # the same event reached through another track
        keep.append((d, k, i, j)); used.update((i, j))
    return keep

def walk_to(sa, sb, a0, a1, nstep):
    """Carry both branches from a0 to a1 in nstep equal steps; return (A, B) at a1."""
    A, B = sa, sb
    for t in range(1, nstep+1):
        at = a0 + (a1-a0)*mp.mpf(t)/nstep
        A = polish(A, at); B = polish(B, at)
        if A is None or B is None: return None
    return (A, B)

def walk(sa, sb, a0, aframes):
    """Continue both branches through the list of a-values, each seeded from the last."""
    out = []
    A, B = sa, sb
    for a in aframes:
        A = polish(A, a); B = polish(B, a)
        if A is None or B is None: return None
        out.append((a, A, B))
    return out

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--frames", default=".hz_encs")
    ap.add_argument("--keep-frames", action="store_true")
    args = ap.parse_args()

    tr = load_tower()
    enc = find_encounters(tr)
    print("[info] %d encounters with d <= %.2f" % (len(enc), DMAX))

    panels = []
    for (d_grid, k, i, j) in enc:
        a_c, s1 = tr[k][i]; _, s2 = tr[k][j]
        a_c = mp.mpf(repr(a_c))
        sa = mp.mpc(float(np.real(s1)), float(np.imag(s1)))
        sb = mp.mpc(float(np.real(s2)), float(np.imag(s2)))
        # widen the a-range by walking outward until the pair has visibly separated
        half = STEP
        while half <= HALF_MAX:
            left = walk(sa, sb, a_c, [a_c - half])
            right = walk(sa, sb, a_c, [a_c + half])
            if left and right:
                dl = float(abs(left[0][1]-left[0][2])); dr = float(abs(right[0][1]-right[0][2]))
                if dl > max(3*d_grid, 0.45) and dr > max(3*d_grid, 0.45): break
            half += STEP
        # coarse scan first, so that the middle frame really is the minimum
        scan = []
        for leg in (-1, 1):
            A, B = sa, sb
            for t in range(1, 41):
                at = a_c + leg*half*mp.mpf(t)/40
                A = polish(A, at); B = polish(B, at)
                if A is None or B is None: break
                scan.append((at, A, B, float(abs(A-B))))
        if not scan:
            print("[warn] lost a branch near Im s = %.1f" % float(mp.im(sa))); continue
        # the dip is V-shaped, so a scan point can miss it: golden-section with continuation
        scan.sort(key=lambda q: float(q[0]))
        jm = min(range(len(scan)), key=lambda q: scan[q][3])
        lo = scan[max(0, jm-1)][0]; hi = scan[min(len(scan)-1, jm+1)][0]
        def d_at(a):
            st = walk_to(sa, sb, a_c, a, max(1, int(abs(a-a_c)/mp.mpf('0.0004'))+1))
            return float(abs(st[0]-st[1])) if st is not None else mp.inf
        g = (mp.sqrt(5)-1)/2
        x1, x2 = hi-g*(hi-lo), lo+g*(hi-lo); f1, f2 = d_at(x1), d_at(x2)
        for _ in range(26):
            if f1 < f2:
                hi, x2, f2 = x2, x1, f1; x1 = hi-g*(hi-lo); f1 = d_at(x1)
            else:
                lo, x1, f1 = x1, x2, f2; x2 = lo+g*(hi-lo); f2 = d_at(x2)
        a_ref = (lo+hi)/2
        # final frame grid, centred on a_ref, built outward in small steps
        m = NFR//2
        st = walk_to(sa, sb, a_c, a_ref, max(1, int(abs(a_ref-a_c)/mp.mpf('0.0005'))+1))
        if st is None:
            print("[warn] lost a branch reaching its minimum near Im s = %.1f"
                  % float(mp.im(sa))); continue
        pa, pb = st
        af = [a_ref + half*mp.mpf(t)/m for t in range(-m, m+1)]
        left = walk(pa, pb, a_ref, list(reversed(af[:m])))
        right = walk(pa, pb, a_ref, af[m+1:])
        if left is None or right is None:
            print("[warn] lost a branch near Im s = %.1f" % float(mp.im(sa))); continue
        seq = left[::-1] + [(a_ref, pa, pb)] + right
        A = [q[1] for q in seq]; B = [q[2] for q in seq]
        DD = [float(abs(x-y)) for x, y in zip(A, B)]
        jmin = int(np.argmin(DD)); dmin = DD[jmin]
        # reject a spurious minimum (the two branches would have collapsed onto one root)
        if dmin < 1e-6:
            print("[warn] branches collapsed near Im s = %.1f, skipped" % float(mp.im(sa))); continue
        ra = [float(mp.re(z)) for z in A]; ia = [float(mp.im(z)) for z in A]
        rb = [float(mp.re(z)) for z in B]; ib = [float(mp.im(z)) for z in B]
        cx, cy = (min(ra+rb)+max(ra+rb))/2, (min(ia+ib)+max(ia+ib))/2
        wx = max(max(ra+rb)-min(ra+rb), 1.6*dmin, 0.25)*0.72
        wy = max(max(ia+ib)-min(ia+ib), 1.6*dmin, 0.25)*0.72
        panels.append(dict(a_c=a_c, a_ref=a_ref, half=half, A=A, B=B, DD=DD, jmin=jmin,
                           dmin=dmin, xlim=(cx-wx, cx+wx), ylim=(cy-wy, cy+wy),
                           label=float(mp.im(A[jmin])),
                           v1=vabs(A[jmin], seq[jmin][0]), v2=vabs(B[jmin], seq[jmin][0])))
        print("  min d=%.4f at a=%.6f, Im s=%.2f, |v|=%.0f/%.0f, half-range %.4f, d at ends %.2f/%.2f"
              % (dmin, float(seq[jmin][0]), float(mp.im(A[jmin])),
                 panels[-1]["v1"], panels[-1]["v2"], float(half), DD[0], DD[-1]))

    with open(os.path.join(HERE, "hurwitz_zeros_encounters.csv"), "w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(["panel", "frame", "a", "Re A", "Im A", "Re B", "Im B", "d", "d_min"])
        for q, P in enumerate(panels):
            m = NFR//2
            for j in range(NFR+1):
                w.writerow([q, j, "%.8f" % float(P["a_ref"] + P["half"]*mp.mpf(j-m)/m),
                            "%.12g" % float(mp.re(P["A"][j])), "%.12g" % float(mp.im(P["A"][j])),
                            "%.12g" % float(mp.re(P["B"][j])), "%.12g" % float(mp.im(P["B"][j])),
                            "%.6f" % P["DD"][j], "%.6f" % P["dmin"]])
    print("[info] wrote hurwitz_zeros_encounters.csv")

    cA, cB = plt.cm.turbo(0.12), plt.cm.turbo(0.86)
    n = len(panels); ncol = min(2, n); nrow = int(np.ceil(n/ncol))
    fig = plt.figure(figsize=(4.30*ncol, 3.05*nrow), dpi=105)
    gs = fig.add_gridspec(nrow, ncol, left=0.05, right=0.99, top=0.88, bottom=0.06,
                          wspace=0.24, hspace=0.36)
    allax = [fig.add_subplot(gs[r, c]) for r in range(nrow) for c in range(ncol)]
    axes = allax[:n]
    for ax in allax[n:]: ax.axis('off')
    insets = [ax.inset_axes([0.60, 0.08, 0.37, 0.26]) for ax in axes]
    for ax, P in zip(axes, panels):
        ax.set_xlim(*P["xlim"]); ax.set_ylim(*P["ylim"]); ax.set_facecolor('#fbfaf7')
        ax.tick_params(labelsize=7, length=2.5)
        ax.set_xlabel(r"$\mathrm{Re}\,s$", fontsize=8, labelpad=1)
        ax.set_ylabel(r"$\mathrm{Im}\,s$", fontsize=8, labelpad=1)
    fig.suptitle("the %d closest encounters — each panel its own zoom" % n, fontsize=11)
    fig.text(0.5, 0.925, "normalized time: every pair is closest at the middle frame",
             ha='center', fontsize=8, color='0.35')

    def draw(j):
        for ax, ins, P in zip(axes, insets, panels):
            for art in list(ax.lines)+list(ax.collections): art.remove()
            lo = max(0, j-TAIL)
            for Z, col in ((P["A"], cA), (P["B"], cB)):
                X = [float(mp.re(z)) for z in Z]; Y = [float(mp.im(z)) for z in Z]
                segs = [[[X[t], Y[t]], [X[t+1], Y[t+1]]] for t in range(lo, j)]
                cols = [(col[0], col[1], col[2], 0.88*(0.25+0.75*(t-lo+1)/max(1, j-lo))**1.5)
                        for t in range(lo, j)]
                if segs: ax.add_collection(LineCollection(segs, colors=cols, linewidths=2.0,
                                                          capstyle='round', zorder=4))
                ax.plot(X[j], Y[j], 'o', ms=9, mfc=col, mec='w', mew=1.3, zorder=6)
            ax.plot([float(mp.re(P["A"][j])), float(mp.re(P["B"][j]))],
                    [float(mp.im(P["A"][j])), float(mp.im(P["B"][j]))],
                    color='k', lw=0.7, ls=(0, (2, 2)), zorder=5)
            m = NFR//2
            ax.text(0.04, 0.95, r"$a$ = %.5f" % float(P["a_ref"] + P["half"]*mp.mpf(j-m)/m),
                    transform=ax.transAxes, va='top', fontsize=9,
                    bbox=dict(fc='w', ec='0.8', alpha=0.9, pad=2))
            ax.text(0.04, 0.06, "$d$ = %.4f" % P["DD"][j], transform=ax.transAxes, va='bottom',
                    fontsize=9, bbox=dict(fc='w', ec='0.8', alpha=0.9, pad=2))
            ax.set_title(r"$\mathrm{Im}\,s\approx%.1f$:  $d_{\min}=%.3f$,  $|v|=%.0f$ and $%.0f$"
                         % (P["label"], P["dmin"], P["v1"], P["v2"]), fontsize=8.5)
            for l in list(ins.lines): l.remove()
            ins.plot(range(NFR+1), P["DD"], color='0.45', lw=0.9)
            ins.plot([j], [P["DD"][j]], 'o', ms=4, mfc='k', mec='w', mew=0.6)
            ins.set_xticks([]); ins.set_yticks([0, max(P["DD"])])
            ins.tick_params(labelsize=6, length=1.5, pad=1)
            ins.set_facecolor('#f2f0ea')
        return fig

    os.makedirs(args.frames, exist_ok=True)
    for j in range(NFR+1):
        draw(j); fig.savefig(os.path.join(args.frames, "f%03d.png" % j))
        if j % 30 == 0: print("  frame %d/%d" % (j, NFR), flush=True)
    print("[info] frames rendered"); plt.close(fig)

    mp4 = os.path.join(HERE, "hurwitz_zeros_encounters.mp4")
    if shutil.which("ffmpeg"):
        subprocess.run(["ffmpeg","-y","-loglevel","error","-framerate","16",
                        "-i", os.path.join(args.frames,"f%03d.png"), "-c:v","libx264",
                        "-crf","19","-vf","scale=trunc(iw/2)*2:trunc(ih/2)*2","-pix_fmt","yuv420p", mp4], check=True)
        print("[info] wrote", mp4)
    from PIL import Image
    ims = [Image.open(os.path.join(args.frames,"f%03d.png" % j)).convert("RGB").resize((900, 760), Image.LANCZOS)
             .quantize(colors=96, method=Image.MEDIANCUT) for j in range(0, NFR+1, 2)]
    gif = os.path.join(HERE, "hurwitz_zeros_encounters.gif")
    ims[0].save(gif, save_all=True, append_images=ims[1:], duration=90, loop=0, optimize=True)
    print("[info] wrote", gif, "%.1f MB" % (os.path.getsize(gif)/1e6))
    Image.open(os.path.join(args.frames,"f%03d.png" % (NFR//2))).save(
        os.path.join(HERE, "hurwitz_zeros_encounters.png"))
    print("[info] wrote still")
    if not args.keep_frames: shutil.rmtree(args.frames, ignore_errors=True)

if __name__ == "__main__":
    main()
